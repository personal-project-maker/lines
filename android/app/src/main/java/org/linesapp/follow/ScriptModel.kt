package org.linesapp.follow

import org.json.JSONArray
import org.json.JSONObject
import java.io.ByteArrayInputStream
import java.util.zip.ZipInputStream
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min

/** A prompt into your ear at a word: your own words, or (text = null) the next 5 words. */
class Feed(var text: String?, var always: Boolean)

class Item(val cue: String?, var t: String, val u: String?) {
    var skip = false
    val skipWords = HashSet<Int>()
    var orig: String? = null
    var looked = 0                  // times you've had to look at this line
    var readAloud = false           // one of your lines the phone reads for you
    var note: String? = null        // a director's or blocking note on this line
    val marks = HashMap<Int, String>() // word index -> "pause" or "breath", shown after that word
    val feeds = HashMap<Int, Feed>()   // word index -> feed point
    var feedZone = false               // feed me if I pause anywhere in this line
    var lookedAt = 0L
    var extra: JSONObject? = null   // any other fields, kept as they were

    fun words(): List<String> = t.split(Regex("\\s+")).filter { it.isNotEmpty() }
}
class Scene(val id: String, val title: String, val pre: Boolean, val items: MutableList<Item>) {
    var skip = false
    var feedZone = false               // feed me if I pause anywhere in this scene
    var extra: JSONObject? = null
}
class Script(val title: String, val scenes: List<Scene>) {
    fun toJson(): String {
        val o = JSONObject()
        o.put("title", title)
        val arr = JSONArray()
        for (sc in scenes) {
            val so = copyOf(sc.extra)
            so.put("id", sc.id); so.put("title", sc.title); so.put("pre", sc.pre)
            if (sc.skip) so.put("skip", true) else so.remove("skip")
            if (sc.feedZone) so.put("feedZone", true) else so.remove("feedZone")
            val items = JSONArray()
            for (it in sc.items) {
                val io = copyOf(it.extra)
                if (it.cue != null) io.put("cue", it.cue) else io.put("u", it.u?.toIntOrNull() ?: it.u)
                io.put("t", it.t)
                if (it.skip) io.put("skip", true) else io.remove("skip")
                if (it.skipWords.isNotEmpty()) io.put("skipWords", JSONArray(it.skipWords.sorted())) else io.remove("skipWords")
                if (it.orig != null) io.put("orig", it.orig) else io.remove("orig")
                if (it.readAloud) io.put("readAloud", true) else io.remove("readAloud")
                if (!it.note.isNullOrBlank()) io.put("note", it.note) else io.remove("note")
                if (it.feedZone) io.put("feedZone", true) else io.remove("feedZone")
                if (it.feeds.isNotEmpty()) {
                    val fo = JSONObject()
                    for ((k, f) in it.feeds) { val one = JSONObject(); if (!f.text.isNullOrBlank()) one.put("t", f.text); one.put("always", f.always); fo.put(k.toString(), one) }
                    io.put("feeds", fo)
                } else io.remove("feeds")
                if (it.marks.isNotEmpty()) { val mo = JSONObject(); for ((k, v) in it.marks) mo.put(k.toString(), v); io.put("marks", mo) } else io.remove("marks")
                if (it.looked > 0) { io.put("looked", it.looked); io.put("lookedAt", it.lookedAt) } else { io.remove("looked"); io.remove("lookedAt") }
                items.put(io)
            }
            so.put("items", items)
            arr.put(so)
        }
        o.put("scenes", arr)
        return o.toString()
    }
    private fun copyOf(x: JSONObject?): JSONObject = if (x == null) JSONObject() else JSONObject(x.toString())
}

/** A word on screen. si/ii/wi = scene, item and word index in the script. from == to means it isn't followed. */
class DispWord(val w: String, val from: Int, val to: Int, val si: Int, val ii: Int, val wi: Int, val skipped: Boolean) {
    var charStart = 0
    var charEnd = 0
}

class LineUnit(val id: String, val sceneIdx: Int, val itemIdx: Int, val text: String, val idx: Int) {
    var start = 0
    var end = 0
    val disp = ArrayList<DispWord>()
    var anchorChar = -1
}

/** Text normalisation, the same rules as the web version of Lines. */
object Words {
    private val ONES = listOf("zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
        "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen", "nineteen")
    private val TENS = listOf("", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety")
    private val ALIAS = mapOf("okay" to "ok", "mister" to "mr", "hr" to "hour", "hrs" to "hours", "ya" to "you",
        "gonna" to "going", "cause" to "because", "cos" to "because")
    val STOP: Set<String> = ("a an the and of to so but then in on at is it its i im me my we our you your they them " +
        "their he she his her that this these those as or if for with be been was are am do did dont just oh well now " +
        "yes no not by from up all").split(" ").toSet()
    val FILLER = setOf("um", "uh", "er", "erm", "ah", "hmm", "mm", "uhm")

    fun numWords(n: Int): String = when {
        n < 20 -> ONES[n]
        n < 100 -> TENS[n / 10] + (if (n % 10 != 0) " " + ONES[n % 10] else "")
        n < 1000 -> ONES[n / 100] + " hundred" + (if (n % 100 != 0) " and " + numWords(n % 100) else "")
        n < 10000 -> numWords(n / 1000) + " thousand" + (if (n % 1000 != 0) " " + numWords(n % 1000) else "")
        else -> n.toString()
    }

    private val reApos = Regex("[’‘`]")
    private val reQuotes = Regex("[“”\"«»]")
    private val reDash = Regex("[–—]")
    private val reSplit = Regex("[\\s\\-/]+")
    private val reKeep = Regex("[^a-z0-9'*]")
    private val rePart = Regex("\\d+|[a-z*]+")

    fun toks(input: String): List<String> {
        val out = ArrayList<String>()
        val s = input.lowercase().replace(reApos, "'").replace(reQuotes, " ").replace("…", " ").replace(reDash, " ")
        for (p0 in s.split(reSplit)) {
            val piece = p0.replace(reKeep, "").replace("'", "")
            if (piece.isEmpty()) continue
            for (m in rePart.findAll(piece)) {
                val r = m.value
                if (r.all { it.isDigit() }) {
                    val n = if (r.length > 9) -1 else r.toInt()
                    if (n < 0) { out.add(r); continue }
                    if (r.length == 4 && n in 1100..2099 && n % 100 != 0) {
                        out.addAll((numWords(n / 100) + " " + numWords(n % 100)).split(" "))
                    } else {
                        out.addAll(numWords(n).split(" ").filter { it != "and" || n < 100 })
                    }
                } else if (r == "mph") {
                    out.addAll(listOf("miles", "per", "hour"))
                } else {
                    out.add(ALIAS[r] ?: r)
                }
            }
        }
        return out
    }

    /** Words in the form the speech recogniser uses (keeps apostrophes), for the vocabulary list. */
    fun vocab(input: String): List<String> {
        val out = ArrayList<String>()
        val s = input.lowercase().replace(reApos, "'").replace(reDash, " ")
        for (p0 in s.split(Regex("[^a-z0-9']+"))) {
            val w = p0.trim('\'')
            if (w.isEmpty()) continue
            if (w.all { it.isDigit() }) out.addAll(toks(w)) else out.add(w)
        }
        return out
    }

    private fun lev(a: String, b: String): Int {
        val m = a.length; val n = b.length
        if (m == 0) return n
        if (n == 0) return m
        var p = IntArray(n + 1) { it }
        for (i in 1..m) {
            val c = IntArray(n + 1); c[0] = i
            for (j in 1..n) c[j] = min(min(p[j] + 1, c[j - 1] + 1), p[j - 1] + (if (a[i - 1] == b[j - 1]) 0 else 1))
            p = c
        }
        return p[n]
    }

    /** Script word -> words the recogniser has repeatedly heard instead, for this person's voice. */
    val learned = HashMap<String, MutableSet<String>>()
    /** How readily the cursor moves: 0 careful, 1 balanced, 2 quick. */
    @Volatile var sensitivity = 1

    /** a = expected script word, b = heard word. */
    fun eq(a: String, b: String): Boolean {
        if (a == b) return true
        if (learned[a]?.contains(b) == true) return true
        if (a.isEmpty() || b.isEmpty()) return false
        if (b.contains('*') && b[0] == a[0]) return true
        if (a.length >= 4 && b.length >= 4 && 1.0 - lev(a, b).toDouble() / max(a.length, b.length) >= 0.75) return true
        if (a.length >= 3 && b.length >= 3 && (a + "s" == b || b + "s" == a)) return true
        return false
    }
}

object ScriptLoader {
    fun parse(bytes: ByteArray): Script {
        if (bytes.size > 4 && bytes[0] == 'P'.code.toByte() && bytes[1] == 'K'.code.toByte()) return fromLines(docxParagraphs(bytes), "My script")
        val txt = String(bytes, Charsets.UTF_8).removePrefix("﻿").trim()
        if (txt.startsWith("{")) return fromJson(JSONObject(txt))
        return fromLines(txt.split(Regex("\\r?\\n")), "My script")
    }

    private fun fromJson(o: JSONObject): Script {
        val scenesArr: JSONArray = o.getJSONArray("scenes")
        val scenes = ArrayList<Scene>()
        var auto = 0
        for (i in 0 until scenesArr.length()) {
            val sc = scenesArr.getJSONObject(i)
            val itemsArr = sc.optJSONArray("items") ?: JSONArray()
            val items = ArrayList<Item>()
            for (k in 0 until itemsArr.length()) {
                val it = itemsArr.optJSONObject(k) ?: continue
                val t = it.optString("t", "")
                val cue = it.optString("cue", "")
                val item = if (cue.isNotEmpty()) Item(cue, t, null)
                    else Item(null, t, if (it.has("u")) it.get("u").toString() else "auto${++auto}")
                item.skip = it.optBoolean("skip", false)
                val sw = it.optJSONArray("skipWords")
                if (sw != null) for (k in 0 until sw.length()) item.skipWords.add(sw.optInt(k))
                if (it.has("orig")) item.orig = it.optString("orig")
                item.readAloud = it.optBoolean("readAloud", false)
                if (it.has("note")) item.note = it.optString("note").ifBlank { null }
                item.feedZone = it.optBoolean("feedZone", false)
                it.optJSONObject("feeds")?.let { fo -> for (k in fo.keys()) { val wi = k.toIntOrNull() ?: continue; val one = fo.optJSONObject(k) ?: continue
                    item.feeds[wi] = Feed(one.optString("t", "").ifBlank { null }, one.optBoolean("always", false)) } }
                it.optJSONObject("marks")?.let { mo -> for (k in mo.keys()) k.toIntOrNull()?.let { wi -> item.marks[wi] = mo.optString(k) } }
                item.looked = it.optInt("looked", 0)
                item.lookedAt = it.optLong("lookedAt", 0L)
                val extra = JSONObject(it.toString())
                for (key in listOf("cue", "t", "u", "skip", "skipWords", "orig", "looked", "lookedAt", "readAloud", "note", "marks", "feedZone", "feeds")) extra.remove(key)
                if (extra.length() > 0) item.extra = extra
                items.add(item)
            }
            val scene = Scene(sc.optString("id", (i + 1).toString()), sc.optString("title", ""), sc.optBoolean("pre", false), items)
            scene.skip = sc.optBoolean("skip", false)
            scene.feedZone = sc.optBoolean("feedZone", false)
            val sx = JSONObject(sc.toString())
            for (key in listOf("id", "title", "pre", "items", "skip", "feedZone")) sx.remove(key)
            if (sx.length() > 0) scene.extra = sx
            scenes.add(scene)
        }
        return Script(o.optString("title", "My script"), scenes)
    }

    private fun fromLines(lines: List<String>, title: String): Script {
        var n = 0
        val items = lines.map { it.trim() }.filter { it.isNotEmpty() }.map { Item(null, it, (++n).toString()) }.toMutableList()
        return Script(title, listOf(Scene("1", "Script", false, items)))
    }

    private fun docxParagraphs(bytes: ByteArray): List<String> {
        var xml = ""
        ZipInputStream(ByteArrayInputStream(bytes)).use { z ->
            while (true) {
                val e = z.nextEntry ?: break
                if (e.name == "word/document.xml") { xml = z.readBytes().toString(Charsets.UTF_8); break }
            }
        }
        val paras = ArrayList<String>()
        val pRe = Regex("<w:p[ >].*?</w:p>", RegexOption.DOT_MATCHES_ALL)
        val tRe = Regex("<w:t(?: [^>]*)?>(.*?)</w:t>", RegexOption.DOT_MATCHES_ALL)
        for (pm in pRe.findAll(xml)) {
            val sb = StringBuilder()
            for (tm in tRe.findAll(pm.value)) sb.append(tm.groupValues[1])
            val s = sb.toString().replace("&amp;", "&").replace("&lt;", "<").replace("&gt;", ">")
                .replace("&quot;", "\"").replace("&apos;", "'").trim()
            if (s.isNotEmpty()) paras.add(s)
        }
        return paras
    }
}

/** Your lines as one flat list of words, plus the matcher that keeps a cursor in them. */
class FollowModel(val script: Script) {
    val units = ArrayList<LineUnit>()
    val E = ArrayList<String>()
    private val eUnit = ArrayList<Int>()

    init {
        script.scenes.forEachIndexed { si, sc ->
            sc.items.forEachIndexed { ii, it ->
                if (it.cue == null) {
                    val u = LineUnit(it.u ?: "", si, ii, it.t, units.size)
                    u.start = E.size
                    it.words().forEachIndexed { wi, w ->
                        val skipped = sc.skip || it.skip || wi in it.skipWords
                        val tk = if (skipped) emptyList() else Words.toks(w)
                        u.disp.add(DispWord(w, E.size, E.size + tk.size, si, ii, wi, skipped))
                        for (t in tk) { E.add(t); eUnit.add(u.idx) }
                    }
                    u.end = E.size
                    units.add(u)
                }
            }
        }
    }

    /** Other characters' words, in order, each with the start of your next line after it (cue matching). */
    val cueE = ArrayList<String>()
    val cueNext = ArrayList<Int>()
    /** Other characters' words in the recogniser's spelling, with the start of your next line after them. */
    val cueVocab = ArrayList<Pair<Int, String>>()
    val cueSi = ArrayList<Int>()
    val cueIi = ArrayList<Int>()
    private val cueIndex: List<Int> by lazy { List(cueE.size) { it } }

    init {
        val byKey = HashMap<Long, LineUnit>()
        for (u in units) byKey[u.sceneIdx * 100000L + u.itemIdx] = u
        val pendE = ArrayList<Int>(); val pendV = ArrayList<Int>()
        script.scenes.forEachIndexed { si, sc ->
            sc.items.forEachIndexed { ii, it ->
                if (it.cue != null) {
                    if (sc.skip || it.skip) return@forEachIndexed
                    for (t in Words.toks(it.t)) { cueE.add(t); cueNext.add(-1); cueSi.add(si); cueIi.add(ii); pendE.add(cueE.size - 1) }
                    for (v in Words.vocab(it.t)) { cueVocab.add(-1 to v); pendV.add(cueVocab.size - 1) }
                } else {
                    val u = byKey[si * 100000L + ii] ?: return@forEachIndexed
                    if (u.end <= u.start) return@forEachIndexed
                    for (k in pendE) cueNext[k] = u.start
                    for (k in pendV) cueVocab[k] = u.start to cueVocab[k].second
                    pendE.clear(); pendV.clear()
                }
            }
        }
        for (k in pendE) cueNext[k] = E.size
        for (k in pendV) cueVocab[k] = E.size to cueVocab[k].second
    }

    /** First followed word at or after this word (scene, item, word), as a cursor position. */
    fun posFor(si: Int, ii: Int, wi: Int): Int {
        for (u in units) {
            if (u.sceneIdx < si || (u.sceneIdx == si && u.itemIdx < ii)) continue
            for (d in u.disp) {
                if (u.sceneIdx == si && u.itemIdx == ii && d.wi < wi) continue
                if (d.from < d.to) return d.from
            }
        }
        return E.size
    }

    /** Every followed word in the recogniser's spelling, with the cursor position it starts at. */
    private val vocabSeq: List<Pair<Int, String>> by lazy {
        val out = ArrayList<Pair<Int, String>>()
        for (u in units) for (d in u.disp) if (!d.skipped && d.from < d.to) for (v in Words.vocab(d.w)) out.add(d.from to v)
        out
    }

    /**
     * What the recogniser should listen for: the script's own 2- and 4-word phrases around the cursor
     * (so it prefers your actual lines, in order), plus every single word in the script (so jumps still work).
     */
    fun windowGrammar(p: Int, back: Int = 40, ahead: Int = 400, ns: IntArray = intArrayOf(4, 2), cues: Boolean = false): String {
        val set = LinkedHashSet<String>()
        val win = vocabSeq.filter { it.first >= p - back && it.first <= p + ahead }.map { it.second }
        for (n in ns) for (i in 0..win.size - n) set.add(win.subList(i, i + n).joinToString(" "))
        if (cues) {
            val cw = cueVocab.filter { it.first >= p - back && it.first <= p + ahead }.map { it.second }
            for (n in ns) for (i in 0..cw.size - n) set.add(cw.subList(i, i + n).joinToString(" "))
            for (v in cueVocab) set.add(v.second)
        }
        for (v in vocabSeq) set.add(v.second)
        val arr = JSONArray()
        for (w in set) arr.put(w)
        arr.put("[unk]")
        return arr.toString()
    }

    /** Whole lines of yours from the cursor on, as hints for Android's own recogniser. */
    fun linesAhead(p: Int, count: Int = 40): ArrayList<String> {
        val out = ArrayList<String>()
        for (u in units) { if (u.end <= p || u.start == u.end) continue; out.add(u.text); if (out.size >= count) break }
        return out
    }

    /**
     * Lines up what was heard with the script words it covered, and returns the words that came out
     * differently (script word to heard word), for learning this person's voice.
     */
    fun mishearings(heard: List<String>, from: Int, to: Int): List<Pair<String, String>> {
        if (from < 0 || to > E.size || to <= from || heard.isEmpty() || to - from > heard.size + 6) return emptyList()
        val exp = E.subList(from, to)
        val n = exp.size; val m = heard.size
        val dp = Array(n + 1) { IntArray(m + 1) }
        for (i in 0..n) dp[i][0] = i
        for (j in 0..m) dp[0][j] = j
        for (i in 1..n) for (j in 1..m) dp[i][j] = minOf(dp[i - 1][j] + 1, dp[i][j - 1] + 1, dp[i - 1][j - 1] + (if (Words.eq(exp[i - 1], heard[j - 1])) 0 else 1))
        // too different overall to trust
        if (dp[n][m] > maxOf(2, n / 3)) return emptyList()
        val out = ArrayList<Pair<String, String>>()
        var i = n; var j = m
        while (i > 0 && j > 0) {
            val same = Words.eq(exp[i - 1], heard[j - 1])
            if (dp[i][j] == dp[i - 1][j - 1] + (if (same) 0 else 1)) {
                val e = exp[i - 1]; val h = heard[j - 1]
                // ignore split or joined words ("washouts" heard as "wash outs"): not a mishearing
                if (!same && e.length >= 2 && h.length >= 2 && !e.contains(h) && !h.contains(e)) out.add(e to h)
                i--; j--
            } else if (dp[i][j] == dp[i - 1][j] + 1) i-- else j--
        }
        return out
    }

    /** The word the cursor is on, as (scene, item, word), or null at the end. */
    fun refFor(p: Int): Triple<Int, Int, Int>? {
        for (u in units) for (d in u.disp) if (d.from < d.to && d.to > p) return Triple(d.si, d.ii, d.wi)
        return null
    }

    fun unitAt(p: Int): LineUnit? = if (p < 0 || p >= E.size) null else units[eUnit[p]]

    fun grammarJson(): String {
        val set = LinkedHashSet<String>()
        for (u in units) for (d in u.disp) if (!d.skipped) set.addAll(Words.vocab(d.w))
        val arr = JSONArray()
        for (w in set) arr.put(w)
        arr.put("[unk]")
        return arr.toString()
    }

    /**
     * Local alignment of the last few heard words against the script around the cursor p.
     * Returns the new cursor position, or null to stay put.
     */
    fun locate(T: List<String>, p: Int): Int? {
        lastMatched = false
        val n = T.size
        if (n == 0) return null
        val lo = max(0, p - 40)
        val hi = min(E.size, p + 80)
        val m = hi - lo
        if (m <= 0) return null
        val sc = Array(n + 1) { DoubleArray(m + 1) }
        val mt = Array(n + 1) { IntArray(m + 1) }
        val ct = Array(n + 1) { IntArray(m + 1) }
        val nm = Array(n + 1) { IntArray(m + 1) }
        val nc = Array(n + 1) { IntArray(m + 1) }
        val endHit = Array(n + 1) { BooleanArray(m + 1) }
        for (i in 1..n) for (j in 1..m) {
            val ei = lo + j - 1
            val e = E[ei]
            val hit = Words.eq(e, T[i - 1])
            val content = e !in Words.STOP
            val w = if (content) 2.0 else 1.0
            val fresh = ei >= p
            var v = 0.0; var si = -1; var sj = -1; var add = 0
            val dg = sc[i - 1][j - 1] + (if (hit) w else -1.5)
            if (dg > v) { v = dg; si = i - 1; sj = j - 1; add = if (hit) 1 else 0 }
            val up = sc[i - 1][j] - 1.0          // extra word heard
            if (up > v) { v = up; si = i - 1; sj = j; add = 0 }
            val lf = sc[i][j - 1] - 0.8          // script word skipped
            if (lf > v) { v = lf; si = i; sj = j - 1; add = 0 }
            sc[i][j] = v
            if (si >= 0) {
                mt[i][j] = mt[si][sj] + add
                ct[i][j] = ct[si][sj] + (if (add == 1 && content) 1 else 0)
                nm[i][j] = nm[si][sj] + (if (add == 1 && fresh) 1 else 0)
                nc[i][j] = nc[si][sj] + (if (add == 1 && fresh && content) 1 else 0)
                endHit[i][j] = add == 1 && si == i - 1 && sj == j - 1
            }
        }
        var bestRank = Double.NEGATIVE_INFINITY
        var bestNp = -1
        // the last few heard words may be wrong (recognisers often garble the end of a phrase)
        for (i in intArrayOf(n, n - 1, n - 2, n - 3)) {
            if (i < 1) continue
            for (j in 1..m) {
                val v = sc[i][j] - 0.5 * (n - i)
                if (v <= 0 || !endHit[i][j]) continue
                val np = lo + j
                val d = np - p
                val ok = when {
                    d == 0 -> v >= 3
                    // clearly on track: one more word is enough (not in careful mode; easier in quick mode)
                    Words.sensitivity == 1 && d in 1..2 && nm[i][j] >= 1 && mt[i][j] >= 3 && v >= 4.5 -> true
                    Words.sensitivity == 2 && d in 1..3 && nm[i][j] >= 1 && mt[i][j] >= 2 && v >= 3.5 -> true
                    d in 1..12 -> if (Words.sensitivity == 0) v >= 4.5 && nm[i][j] >= 2 && nc[i][j] >= 1   // careful
                        else v >= 3.5 && nm[i][j] >= 2 && nc[i][j] >= 1                                     // normal forward movement
                    d > 12 -> v >= 7 && nm[i][j] >= 4 && nc[i][j] >= 2          // skipped ahead
                    else -> d <= -3 && v >= 9 && mt[i][j] >= 5 && ct[i][j] >= 3 // restarted an earlier line
                }
                if (!ok) continue
                val rank = v - 0.06 * abs(d) - (if (d < 0) 2.0 else 0.0)
                if (rank > bestRank) { bestRank = rank; bestNp = np }
            }
        }
        lastMatched = bestNp >= 0
        return if (bestNp >= 0 && bestNp != p) bestNp else null
    }

    /** Whether the last local search matched anything, even "you're still here". */
    var lastMatched = false
        private set

    /** Searches the whole script for what you've just said, for when you've skipped a chunk. */
    fun locateAnywhere(T: List<String>, p: Int): Int? = searchSeq(E, null, T, p, 0, E.size, 5, 3, 8.0)

    /** A bit further ahead (the next few hundred words), accepting a shorter match. */
    fun locateAhead(T: List<String>, p: Int, span: Int = 300): Int? =
        searchSeq(E, null, T, p, max(0, p - 10), min(E.size, p + span), 4, 2, 6.0)

    /** Other characters' lines near your place: returns the start of your next line after the cue heard. */
    /** Like locateCue, but returns which cue word was matched (index into cueE). */
    fun locateCueWord(T: List<String>, p: Int, back: Int = 40, ahead: Int = 400): Int? {
        if (cueE.isEmpty()) return null
        var lo = 0
        while (lo < cueNext.size && cueNext[lo] < p - back) lo++
        var hi = lo
        while (hi < cueNext.size && cueNext[hi] <= p + ahead) hi++
        if (hi <= lo) return null
        return searchSeq(cueE, cueIndex, T, p, lo, hi, 3, 1, 4.5)
    }

    /** How many cue words are left after this one before your next line. */
    fun cueWordsLeft(idx: Int): Int { var k = idx; while (k + 1 < cueNext.size && cueNext[k + 1] == cueNext[idx]) k++; return k - idx }

    /** How many cue words come just before this cursor position (another actor's part before your line). */
    fun cueWordsBefore(p: Int): Int = cueNext.count { it == p }

    fun locateCue(T: List<String>, p: Int, back: Int = 40, ahead: Int = 400): Int? {
        if (cueE.isEmpty()) return null
        var lo = 0
        while (lo < cueNext.size && cueNext[lo] < p - back) lo++
        var hi = lo
        while (hi < cueNext.size && cueNext[hi] <= p + ahead) hi++
        if (hi <= lo) return null
        return searchSeq(cueE, cueNext, T, p, lo, hi, 4, 2, 6.0)
    }

    /**
     * Local alignment of the heard words T against seq[lo until hi]. A place counts if at least minM words
     * match in order, minC of them content words. Among near-equal places (repeated lines) it takes the
     * nearest one ahead of p, then the nearest behind. With mapTo, returns where the matched word maps to.
     */
    private fun searchSeq(seq: List<String>, mapTo: List<Int>?, T: List<String>, p: Int, lo: Int, hi: Int, minM: Int, minC: Int, minV: Double): Int? {
        val n = T.size
        val m = hi - lo
        if (n < minM || m <= 0) return null
        var pv = DoubleArray(m + 1); var pm = IntArray(m + 1); var pc = IntArray(m + 1)
        val candNp = ArrayList<Int>(); val candV = ArrayList<Double>()
        for (i in 1..n) {
            val cv = DoubleArray(m + 1); val cm = IntArray(m + 1); val cc = IntArray(m + 1)
            for (j in 1..m) {
                val e = seq[lo + j - 1]
                val hit = Words.eq(e, T[i - 1])
                val content = e !in Words.STOP
                var v = 0.0; var mm = 0; var c = 0; var end = false
                val dg = pv[j - 1] + (if (hit) (if (content) 2.0 else 1.0) else -1.5)
                if (dg > v) { v = dg; mm = pm[j - 1] + (if (hit) 1 else 0); c = pc[j - 1] + (if (hit && content) 1 else 0); end = hit }
                val up = pv[j] - 1.0
                if (up > v) { v = up; mm = pm[j]; c = pc[j]; end = false }
                val lf = cv[j - 1] - 0.8
                if (lf > v) { v = lf; mm = cm[j - 1]; c = cc[j - 1]; end = false }
                cv[j] = v; cm[j] = mm; cc[j] = c
                if (i >= n - 1 && end && v >= minV && mm >= minM && c >= minC) {
                    candNp.add(if (mapTo != null) mapTo[lo + j - 1] else lo + j)
                    candV.add(v - (if (i < n) 0.5 else 0.0))
                }
            }
            pv = cv; pm = cm; pc = cc
        }
        if (candNp.isEmpty()) return null
        val top = candV.maxOrNull() ?: return null
        var best = -1; var bestKey = Long.MAX_VALUE
        for (k in candNp.indices) {
            if (candV[k] < top - 1.5) continue
            val d = candNp[k] - p
            val key = (if (d >= 0) 0L else 1_000_000L) + kotlin.math.abs(d).toLong()
            if (key < bestKey) { bestKey = key; best = candNp[k] }
        }
        return if (best >= 0) best else null
    }
}
