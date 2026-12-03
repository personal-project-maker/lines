package org.linesapp.follow

import android.Manifest
import android.annotation.SuppressLint
import android.media.AudioDeviceInfo
import android.media.audiofx.AutomaticGainControl
import android.media.audiofx.NoiseSuppressor
import android.view.SubMenu
import android.net.ConnectivityManager
import android.speech.RecognizerIntent
import android.speech.SpeechRecognizer
import android.media.AudioFormat
import android.media.AudioManager
import android.media.AudioRecord
import android.media.MediaRecorder
import android.app.Activity
import android.app.AlertDialog
import android.content.Intent
import android.content.SharedPreferences
import android.content.pm.PackageManager
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.speech.tts.TextToSpeech
import android.speech.tts.UtteranceProgressListener
import android.speech.tts.Voice
import android.text.InputType
import android.text.Spannable
import android.text.SpannableStringBuilder
import android.text.style.ForegroundColorSpan
import android.text.style.RelativeSizeSpan
import android.text.style.StrikethroughSpan
import android.text.style.StyleSpan
import android.text.style.UnderlineSpan
import android.util.TypedValue
import android.view.GestureDetector
import android.view.Gravity
import android.view.MotionEvent
import android.view.View
import android.view.ViewGroup
import android.view.WindowManager
import android.widget.AdapterView
import android.widget.ArrayAdapter
import android.widget.Button
import android.widget.EditText
import android.widget.LinearLayout
import android.widget.PopupMenu
import android.widget.ScrollView
import android.widget.Spinner
import android.widget.TextView
import android.widget.Toast
import org.json.JSONArray
import org.json.JSONObject
import org.vosk.Model
import org.vosk.Recognizer
import org.vosk.android.RecognitionListener
import java.io.File
import java.io.FileOutputStream
import kotlin.concurrent.thread
import java.util.Locale
import kotlin.math.max

class MainActivity : Activity(), RecognitionListener, RemoteHost {
    private val BG = Color.parseColor("#14121A")
    private val PANEL = Color.parseColor("#1F1C28")
    private val PANEL2 = Color.parseColor("#2A2636")
    private val TEXT = Color.parseColor("#F4F1EA")
    private val MUTED = Color.parseColor("#A9A3B8")
    private val DIM = Color.parseColor("#6F6984")
    private val SKIPPED = Color.parseColor("#55506A")
    private val ACCENT = Color.parseColor("#F2C14E")
    private val OK = Color.parseColor("#6FD08C")
    private val LOOKED = Color.parseColor("#FF7A7A")
    private val MARK = Color.parseColor("#7FB2FF")

    private val REQ_MIC = 1
    private val REQ_FILE = 2
    private val MAKER_URL = "https://personal-project-maker.github.io/lines/maker.html"

    private lateinit var prefs: SharedPreferences
    private lateinit var scroll: ScrollView
    private lateinit var text: TextView
    private lateinit var titleView: TextView
    private lateinit var statusView: TextView
    private lateinit var dot: View
    private lateinit var timerView: TextView
    private lateinit var modeRow: LinearLayout
    private lateinit var menuBtn: Button
    private var sceneLabels: List<String> = emptyList()
    private var sceneStarts: List<Int> = emptyList()
    private var locked = false
    private var showNotes = true
    private var lastVoiceAt = 0L      // last time the recogniser heard real words (not just noise)
    private var lastMoveAt = 0L       // last time your place moved
    private var pauseFedPos = -1      // place we already fed after a pause (once per place)
    private val firedFeeds = HashMap<String, Int>()  // always-feeds given this pass: key -> position
    private var feedCounter = 0
    private var blockStartedAt = 0L
    private var grammarCenter = -1000
    private var uttStart = -1
    private val lostBuf = ArrayList<String>()   // words heard since you last matched where it thought you were
    private var lastGlobalTry = 0L
    @Volatile private var starting = false
    private var followOthers = true      // also follow other characters' lines
    private var training = false         // training read-through: learns your voice faster
    private var guessFrom = -1           // auto-scrolling from here because it lost you (-1: not guessing)
    private var guessAcc = 0.0
    private var lastMissAt = 0L          // last time it heard words that didn't match where it thought you were
    private var arrivedAt = 0L           // when your place reached the start of a line
    private var arrivedPos = -1
    private var cueDoneFor = -1          // the line start whose other actors' part has been heard to its end
    private var lastHeardMoveAt = 0L     // last time your place moved because it recognised you
    private var lineEnterAt = 0L         // when you started the current line (for per-line timing)
    private var lineEnterKey = ""
    private var timing = JSONObject()    // line key -> usual milliseconds per word for you
    private val guessSpan = ForegroundColorSpan(Color.parseColor("#FFB86B"))
    private val guessItalic = StyleSpan(Typeface.ITALIC)
    private var commsDevice = false      // a Bluetooth microphone is routed in
    private var cur = "s1"               // which script in the library is open
    private fun k(name: String) = "$name@$cur"
    private val log = java.util.ArrayDeque<String>()   // recent events, for "Send a report"
    private var updateBuild = 0                         // a newer build that's ready to download
    private val APK_URL = "https://github.com/personal-project-maker/lines/releases/download/follow-latest/LinesFollow.apk"
    private var engine = "vosk"          // "vosk" (built-in) or "android" (the phone's own recogniser)
    private var modelAsked = false
    private val FEED_PAUSE_MS = 4000L
    private val REQ_BACKUP_NEW = 3
    private val REQ_RESTORE = 4
    private lateinit var pauseBtn: Button

    private var script: Script? = null
    private var model: FollowModel? = null
    private var words: List<DispWord> = emptyList()
    /** Every scene heading and item on screen: char start, scene, item (-1 = the scene heading). */
    private var anchors: List<IntArray> = emptyList()
    private var p = 0
    private val tail = ArrayList<String>()
    private var lastPartial = ""
    private var statusText = ""
    private var statusLive = false

    private var voskModel: Model? = null
    private var recognizer: Recognizer? = null
    private var speech: Mic? = null
    private var paused = false
    private var visible = false

    private val saidSpan = ForegroundColorSpan(Color.parseColor("#6F6984"))
    private val nowSpan = ForegroundColorSpan(Color.parseColor("#F2C14E"))
    private val nowUnderline = UnderlineSpan()
    private val handler = Handler(Looper.getMainLooper())

    private val baseSp = 24f
    private var fontScale = 1f

    private lateinit var local: LocalServer
    private val online = OnlineLink(this)
    private var shareDialog: AlertDialog? = null
    private var refreshShare: (() -> Unit)? = null
    private var editMode = false
    private var tts: TextToSpeech? = null
    private var ttsReady = false
    private var readOn = false
    private var lastArrival = -1
    private var readingBlock = 0
    private var blockCounter = 0
    private var afterReadPos = -1
    private var showLevel = 0       // 0 whole script, 1 three lines, 2 one line, 3 a few words, 4 one word
    private lateinit var showBtn: Button
    private val hideSpans = ArrayList<Any>()
    private var runs = JSONArray()
    private var runsSavedAt = 0L
    private lateinit var performBtn: Button
    private lateinit var editBtn: Button
    private lateinit var scrollBg: GradientDrawable

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        window.statusBarColor = BG
        window.navigationBarColor = BG
        prefs = getSharedPreferences("lines", MODE_PRIVATE)
        migrateLibrary()
        fontScale = prefs.getFloat("fontScale", 1f)
        showLevel = prefs.getInt("show", 0)
        readOn = prefs.getBoolean("readOn", false)
        showNotes = prefs.getBoolean("showNotes", true)
        locked = prefs.getBoolean("locked", false)
        engine = prefs.getString("engine", "android") ?: "android"
        Words.sensitivity = prefs.getInt("sens", 1)
        followOthers = prefs.getBoolean("followOthers", true)
        timing = try { JSONObject(prefs.getString(k("timing"), "{}") ?: "{}") } catch (_: Exception) { JSONObject() }
        loadLearned()
        note("App started, version ${versionName()}, engine $engine, mic ${prefs.getString("mic", "phone")}")
        checkForUpdate()
        runs = try { JSONArray(prefs.getString(k("runs"), "[]")) } catch (e: Exception) { JSONArray() }
        local = LocalServer(this, this)
        val room = prefs.getString("room", null)
        val key = prefs.getString("key", null)
        if (room != null && key != null) online.setCredentials(room, key) else saveNewCredentials()
        online.route = prefs.getInt("relayRoute", 0).coerceIn(0, OnlineLink.ROUTES.size - 1)
        buildUi()
        loadSavedScript()
        loadSpeechModel()
        initTts()
        if (prefs.getBoolean("shareLocal", false)) local.start()
        if (prefs.getBoolean("shareOnline", false)) online.start()
        handleViewIntent(intent)
    }

    override fun onNewIntent(intent: Intent?) {
        super.onNewIntent(intent)
        handleViewIntent(intent)
    }

    private fun handleViewIntent(i: Intent?) {
        if (i?.action == Intent.ACTION_VIEW) i.data?.let { loadFromUri(it) }
    }

    // ---------------- UI ----------------
    private fun dp(v: Int): Int = TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_DIP, v.toFloat(), resources.displayMetrics).toInt()

    private fun button(label: String, primary: Boolean = false, onClick: () -> Unit): Button {
        val b = Button(this)
        b.text = label
        b.isAllCaps = false
        b.setTextSize(TypedValue.COMPLEX_UNIT_SP, 16f)
        b.setTextColor(if (primary) Color.parseColor("#1B1608") else TEXT)
        b.minHeight = dp(56)
        val bg = GradientDrawable()
        bg.cornerRadius = dp(16).toFloat()
        bg.setColor(if (primary) ACCENT else PANEL2)
        b.background = bg
        b.setPadding(dp(10), dp(8), dp(10), dp(8))
        b.setOnClickListener { onClick() }
        return b
    }

    private fun buildUi() {
        val root = LinearLayout(this)
        root.orientation = LinearLayout.VERTICAL
        root.setBackgroundColor(BG)
        root.setPadding(dp(12), dp(10), dp(12), dp(10))

        // Header: title with status underneath, then the run timer and Menu. Tap the title to jump to a scene.
        val top = LinearLayout(this)
        top.orientation = LinearLayout.HORIZONTAL
        top.gravity = Gravity.CENTER_VERTICAL
        top.setPadding(0, 0, 0, dp(8))
        val head = LinearLayout(this)
        head.orientation = LinearLayout.VERTICAL
        titleView = TextView(this)
        titleView.setTextColor(TEXT)
        titleView.setTypeface(null, Typeface.BOLD)
        titleView.setTextSize(TypedValue.COMPLEX_UNIT_SP, 16f)
        titleView.maxLines = 1
        titleView.ellipsize = android.text.TextUtils.TruncateAt.END
        titleView.contentDescription = "Current scene. Tap to jump to a scene"
        titleView.setOnClickListener { jumpToScene() }
        head.addView(titleView)
        val statusLine = LinearLayout(this)
        statusLine.orientation = LinearLayout.HORIZONTAL
        statusLine.gravity = Gravity.CENTER_VERTICAL
        dot = View(this)
        val dotBg = GradientDrawable(); dotBg.shape = GradientDrawable.OVAL; dotBg.setColor(MUTED)
        dot.background = dotBg
        statusLine.addView(dot, LinearLayout.LayoutParams(dp(10), dp(10)))
        statusView = TextView(this)
        statusView.setTextColor(MUTED)
        statusView.setTextSize(TypedValue.COMPLEX_UNIT_SP, 13f)
        statusView.maxLines = 2
        statusView.setPadding(dp(6), 0, 0, 0)
        statusView.accessibilityLiveRegion = View.ACCESSIBILITY_LIVE_REGION_POLITE
        statusLine.addView(statusView)
        head.addView(statusLine)
        top.addView(head, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))
        timerView = TextView(this)
        timerView.setTextColor(MUTED)
        timerView.setTextSize(TypedValue.COMPLEX_UNIT_SP, 14f)
        timerView.setPadding(dp(8), 0, dp(8), 0)
        timerView.contentDescription = "Time in this run"
        top.addView(timerView)
        menuBtn = button("Menu") { if (locked) confirmUnlock() else showMenu(menuBtn) }
        top.addView(menuBtn)
        root.addView(top)

        // Perform: touching only scrolls, a tap moves you there. Edit: a tap opens skip and wording options.
        modeRow = LinearLayout(this)
        modeRow.orientation = LinearLayout.HORIZONTAL
        modeRow.setPadding(0, 0, 0, dp(8))
        performBtn = button("Perform") { setEditMode(false) }
        editBtn = button("Edit") { setEditMode(true) }
        performBtn.minHeight = dp(44); editBtn.minHeight = dp(44)
        modeRow.addView(performBtn, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).also { it.marginEnd = dp(6) })
        modeRow.addView(editBtn, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).also { it.marginEnd = dp(6) })
        showBtn = button("") { chooseShow() }
        showBtn.minHeight = dp(44)
        modeRow.addView(showBtn, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1.3f))
        updateShowBtn()
        root.addView(modeRow)

        scroll = ScrollView(this)
        scrollBg = GradientDrawable(); scrollBg.cornerRadius = dp(18).toFloat(); scrollBg.setColor(PANEL)
        scroll.background = scrollBg
        text = TextView(this)
        text.setTextColor(TEXT)
        text.setLineSpacing(0f, 1.25f)
        text.setPadding(dp(18), dp(200), dp(18), dp(400))
        applyFont()
        scroll.addView(text, ViewGroup.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))
        root.addView(scroll, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f))
        scroll.setOnScrollChangeListener { _, _, _, _, _ -> scheduleState(400) }

        // tap a word to move there; press and hold for skip and edit options
        val taps = GestureDetector(this, object : GestureDetector.SimpleOnGestureListener() {
            override fun onDown(e: MotionEvent): Boolean = true
            override fun onSingleTapUp(e: MotionEvent): Boolean {
                val off = text.getOffsetForPosition(e.x, e.y)
                if (editMode) { showEditMenu(off); return true }
                tapToJump(off)
                return true
            }
        })
        taps.setIsLongpressEnabled(false)
        // Take the whole touch so the tap is seen when the finger lifts; the scroll box still takes over drags.
        text.setOnTouchListener { _, ev -> taps.onTouchEvent(ev); true }

        val looked = button("I looked") { markLooked() }
        looked.contentDescription = "I looked at the script. Marks this line as not yet learned"
        (looked.background as GradientDrawable).setColor(Color.parseColor("#5A2330"))
        looked.minHeight = dp(64)
        looked.setTextSize(TypedValue.COMPLEX_UNIT_SP, 18f)
        root.addView(looked, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT).also { it.topMargin = dp(10) })

        val bottom = LinearLayout(this)
        bottom.orientation = LinearLayout.HORIZONTAL
        bottom.setPadding(0, dp(8), 0, 0)
        val blp = { LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).also { it.marginEnd = dp(6) } }
        bottom.addView(button("Back a line") { stepLine(-1) }, blp())
        pauseBtn = button("Pause", primary = true) { setPaused(!paused) }
        bottom.addView(pauseBtn, blp())
        bottom.addView(button("Forward a line") { stepLine(1) }, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))
        root.addView(bottom)

        setContentView(root)
        setEditMode(false)
        applyLock()
        handler.post(ticker)
        handler.post(pauseWatch)

        scroll.post {
            val h = scroll.height
            text.setPadding(dp(18), (h * 0.3).toInt(), dp(18), (h * 0.65).toInt())
            setPos(p, smooth = false, force = true)
        }
    }

    private fun setEditMode(on: Boolean) {
        editMode = on
        fun style(b: Button, active: Boolean) {
            val bg = GradientDrawable(); bg.cornerRadius = dp(14).toFloat()
            bg.setColor(if (active) ACCENT else PANEL2)
            b.background = bg
            b.setTextColor(if (active) Color.parseColor("#1B1608") else TEXT)
            b.contentDescription = b.text.toString() + if (active) ", selected" else ""
        }
        style(performBtn, !on); style(editBtn, on)
        if (model != null) redrawKeepingPlace(save = false)
        scrollBg.setStroke(if (on) dp(3) else 0, ACCENT)
        if (on) toast("Edit mode: tap a word or line to skip it or change it")
    }

    private fun showMenu(anchor: View) {
        val m = PopupMenu(this, anchor)
        if (updateBuild > 0) m.menu.add(0, 30, 0, "New version ready: tap to download")
        val rehearse: SubMenu = m.menu.addSubMenu(0, 0, 1, "Rehearse")
        rehearse.add(0, 10, 0, "Jump to scene")
        rehearse.add(0, 7, 1, "Start a new run")
        rehearse.add(0, 6, 2, "My progress")
        rehearse.add(0, 5, 3, "Lines I've looked at")
        rehearse.add(0, 8, 4, "Read other characters aloud").setCheckable(true).setChecked(readOn)
        rehearse.add(0, 13, 5, "Lock for performance")
        rehearse.add(0, 22, 6, if (training) "Stop the training read-through" else "Training read-through").setCheckable(true).setChecked(training)
        val scriptMenu: SubMenu = m.menu.addSubMenu(0, 0, 2, "Script")
        scriptMenu.add(0, 24, 0, "Switch script (${library().length()})")
        scriptMenu.add(0, 12, 0, "Show notes").setCheckable(true).setChecked(showNotes)
        scriptMenu.add(0, 1, 1, "Load a script")
        scriptMenu.add(0, 2, 2, "Make a script (opens the script maker)")
        scriptMenu.add(0, 14, 3, backupMenuLabel())
        scriptMenu.add(0, 15, 4, "Restore from a backup")
        scriptMenu.add(0, 4, 5, "Undo all skips and changes")
        m.menu.add(0, 3, 3, "Share my screen")
        val settings: SubMenu = m.menu.addSubMenu(0, 0, 4, "Settings")
        settings.add(0, 11, 0, "Text size")
        settings.add(0, 9, 1, "Reading aloud")
        settings.add(0, 18, 2, "Microphone")
        settings.add(0, 16, 3, "Speech recogniser")
        settings.add(0, 19, 4, "Following sensitivity")
        settings.add(0, 23, 4, "Follow other characters' lines too").setCheckable(true).setChecked(followOthers)
        settings.add(0, 25, 4, "Auto-scroll when it loses me").setCheckable(true).setChecked(prefs.getBoolean("autoScroll", true))
        settings.add(0, 26, 4, "Reset my timing for this script")
        settings.add(0, 17, 5, "Forget what it's learned about my voice")
        settings.add(0, 20, 6, "Send a report")
        settings.add(0, 21, 7, "Version ${versionName()}: check for updates")
        m.setOnMenuItemClickListener {
            when (it.itemId) {
                1 -> pickScript()
                2 -> try { startActivity(Intent(Intent.ACTION_VIEW, Uri.parse(MAKER_URL))) } catch (e: Exception) { toast("Couldn't open the browser") }
                3 -> showShare()
                4 -> confirmUndoAll()
                5 -> showLooked()
                6 -> showProgress()
                7 -> startNewRun()
                8 -> setReadOn(!readOn)
                9 -> readingSettings()
                10 -> jumpToScene()
                11 -> textSizeDialog()
                12 -> { showNotes = !showNotes; prefs.edit().putBoolean("showNotes", showNotes).apply(); redrawKeepingPlace(save = false); scheduleState() }
                13 -> setLocked(true)
                14 -> backupNow(pickIfNeeded = true)
                15 -> pickRestore()
                16 -> chooseEngine()
                17 -> forgetLearned()
                18 -> chooseMic()
                19 -> chooseSensitivity()
                20 -> sendReport()
                21 -> checkForUpdate(manual = true)
                30 -> downloadUpdate()
                22 -> toggleTraining()
                24 -> chooseScript()
                25 -> { val on = !prefs.getBoolean("autoScroll", true); prefs.edit().putBoolean("autoScroll", on).apply(); if (!on) endGuess()
                    toast(if (on) "Auto-scroll on: it keeps moving at your pace while it's looking for you" else "Auto-scroll off: it waits until it recognises you") }
                26 -> { timing = JSONObject(); prefs.edit().remove(k("timing")).apply(); toast("Timing reset for this script") }
                23 -> setFollowOthers(!followOthers)
            }
            true
        }
        m.show()
    }

    // ---------------- microphone ----------------
    private fun micLabel(d: AudioDeviceInfo): String {
        val kind = when (d.type) {
            AudioDeviceInfo.TYPE_BUILTIN_MIC -> "Phone's own microphone"
            AudioDeviceInfo.TYPE_BLUETOOTH_SCO -> "Bluetooth (call quality)"
            AudioDeviceInfo.TYPE_WIRED_HEADSET -> "Plugged-in headset"
            AudioDeviceInfo.TYPE_USB_HEADSET, AudioDeviceInfo.TYPE_USB_DEVICE -> "USB microphone"
            else -> if (Build.VERSION.SDK_INT >= 31 && d.type == AudioDeviceInfo.TYPE_BLE_HEADSET) "Bluetooth LE" else "Microphone"
        }
        val name = d.productName?.toString()?.trim().orEmpty()
        return if (name.isEmpty() || d.type == AudioDeviceInfo.TYPE_BUILTIN_MIC) kind else "$kind: $name"
    }

    private fun usableMics(): List<AudioDeviceInfo> {
        val am = getSystemService(AUDIO_SERVICE) as AudioManager
        val ok = mutableSetOf(AudioDeviceInfo.TYPE_BUILTIN_MIC, AudioDeviceInfo.TYPE_BLUETOOTH_SCO, AudioDeviceInfo.TYPE_WIRED_HEADSET,
            AudioDeviceInfo.TYPE_USB_HEADSET, AudioDeviceInfo.TYPE_USB_DEVICE)
        if (Build.VERSION.SDK_INT >= 31) ok.add(AudioDeviceInfo.TYPE_BLE_HEADSET)
        // one entry per microphone (phones list their built-in microphones more than once)
        val seen = HashSet<String>()
        return am.getDevices(AudioManager.GET_DEVICES_INPUTS).filter { it.type in ok && seen.add(micLabel(it)) }
    }

    private fun chooseMic() {
        val mics = usableMics()
        val labels = ArrayList<String>(); labels.add("Let Android choose"); labels.addAll(mics.map { micLabel(it) })
        val curLabel = prefs.getString("micLabel", "Phone's own microphone")
        val cur = labels.indexOf(curLabel).let { if (it < 0) (if (prefs.getString("mic", "phone") == "auto") 0 else 1) else it }
        val nr = prefs.getBoolean("nr", true)
        AlertDialog.Builder(this)
            .setTitle("Microphone")
            .setSingleChoiceItems(labels.toTypedArray(), cur) { d, which ->
                if (which == 0) prefs.edit().putString("mic", "auto").remove("micLabel").apply()
                else prefs.edit().putString("mic", "chosen").putString("micLabel", labels[which]).apply()
                d.dismiss()
                note("Microphone set to ${labels[which]}")
                if (which > 0 && (labels[which].startsWith("Bluetooth"))) toast("Bluetooth microphones use call-quality sound, and feeds will play through the headset like a call. Compare it with the phone's microphone.")
                stopListening(); startListening()
            }
            .setNeutralButton(if (nr) "Turn noise reduction off" else "Turn noise reduction on") { _, _ ->
                prefs.edit().putBoolean("nr", !nr).apply(); stopListening(); startListening()
                toast(if (nr) "Noise reduction off" else "Noise reduction on")
            }
            .setNegativeButton("Close", null)
            .show()
        if (engine == "android") toast("This only affects the built-in recogniser. Android's own picks its microphone itself.")
    }

    /** The microphone to record from, by the Microphone setting. Null means let Android choose. */
    private fun chosenInput(): AudioDeviceInfo? {
        if (prefs.getString("mic", "phone") == "auto") return null
        val want = prefs.getString("micLabel", "Phone's own microphone")
        val mics = usableMics()
        return mics.firstOrNull { micLabel(it) == want } ?: mics.firstOrNull { it.type == AudioDeviceInfo.TYPE_BUILTIN_MIC }.also {
            if (want != "Phone's own microphone") note("Chosen microphone \"$want\" isn't connected; using the phone's own")
        }
    }

    /** Bluetooth microphones only send sound while routed like a call. */
    private fun routeBluetooth(dev: AudioDeviceInfo?) {
        val am = getSystemService(AUDIO_SERVICE) as AudioManager
        val bt = dev != null && (dev.type == AudioDeviceInfo.TYPE_BLUETOOTH_SCO || (Build.VERSION.SDK_INT >= 31 && dev.type == AudioDeviceInfo.TYPE_BLE_HEADSET))
        if (!bt) { unrouteBluetooth(); return }
        try {
            if (Build.VERSION.SDK_INT >= 31) {
                val c = am.availableCommunicationDevices.firstOrNull { it.type == dev!!.type && it.productName == dev.productName }
                    ?: am.availableCommunicationDevices.firstOrNull { it.type == dev!!.type || it.type == AudioDeviceInfo.TYPE_BLUETOOTH_SCO }
                if (c != null) { am.setCommunicationDevice(c); commsDevice = true }
            } else {
                @Suppress("DEPRECATION") run { am.mode = AudioManager.MODE_IN_COMMUNICATION; am.startBluetoothSco(); am.isBluetoothScoOn = true }
                commsDevice = true
            }
        } catch (e: Exception) { note("Couldn't route the Bluetooth microphone: ${e.message}") }
    }

    private fun unrouteBluetooth() {
        if (!commsDevice) return
        commsDevice = false
        val am = getSystemService(AUDIO_SERVICE) as AudioManager
        try {
            if (Build.VERSION.SDK_INT >= 31) am.clearCommunicationDevice()
            else @Suppress("DEPRECATION") run { am.stopBluetoothSco(); am.isBluetoothScoOn = false; am.mode = AudioManager.MODE_NORMAL }
        } catch (_: Exception) {}
    }

    // ---------------- following sensitivity ----------------
    private fun chooseSensitivity() {
        val names = arrayOf("Careful: moves only when sure, may lag a little", "Balanced", "Quick: keeps right up, may sometimes move too soon")
        AlertDialog.Builder(this)
            .setTitle("Following sensitivity")
            .setSingleChoiceItems(names, Words.sensitivity) { d, which ->
                Words.sensitivity = which; prefs.edit().putInt("sens", which).apply(); d.dismiss()
                note("Sensitivity set to $which")
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    // ---------------- report ----------------
    private fun note(msg: String) {
        val t = java.text.SimpleDateFormat("HH:mm:ss", java.util.Locale.UK).format(java.util.Date())
        log.addLast("$t $msg")
        while (log.size > 400) log.removeFirst()
    }

    private fun sendReport() {
        val sb = StringBuilder()
        sb.append("Lines Follow report\n")
        sb.append("Version ${versionName()}, Android ${Build.VERSION.RELEASE}, ${Build.MANUFACTURER} ${Build.MODEL}\n")
        sb.append("Recogniser: $engine, microphone: ${prefs.getString("mic", "phone")}, noise reduction: ${prefs.getBoolean("nr", true)}, sensitivity: ${Words.sensitivity}\n")
        sb.append("Reading aloud: $readOn, show: $showLevel, locked: $locked, words learned: ${Words.learned.values.sumOf { it.size }}\n")
        sb.append("Place: word $p of ${model?.E?.size ?: 0}, status: $statusText\n")
        try {
            val am = getSystemService(AUDIO_SERVICE) as AudioManager
            sb.append("Inputs: " + am.getDevices(AudioManager.GET_DEVICES_INPUTS).joinToString { "${it.type}:${it.productName}" } + "\n")
            sb.append("Outputs: " + am.getDevices(AudioManager.GET_DEVICES_OUTPUTS).joinToString { "${it.type}:${it.productName}" } + "\n")
        } catch (_: Exception) {}
        sb.append("\nRecent events:\n")
        for (l in log) sb.append(l).append('\n')
        val i = Intent(Intent.ACTION_SEND)
        i.type = "text/plain"
        i.putExtra(Intent.EXTRA_SUBJECT, "Lines Follow report")
        i.putExtra(Intent.EXTRA_TEXT, sb.toString())
        try { startActivity(Intent.createChooser(i, "Send the report")) } catch (e: Exception) { toast("Couldn't open sharing") }
    }

    // ---------------- updates ----------------
    private fun versionCode(): Long = try {
        val pi = packageManager.getPackageInfo(packageName, 0)
        if (Build.VERSION.SDK_INT >= 28) pi.longVersionCode else @Suppress("DEPRECATION") pi.versionCode.toLong()
    } catch (_: Exception) { 0L }

    private fun versionName(): String = try { packageManager.getPackageInfo(packageName, 0).versionName ?: "?" } catch (_: Exception) { "?" }

    /** Asks GitHub which build is newest; the release notes say "Build N". */
    private fun checkForUpdate(manual: Boolean = false) {
        thread {
            val n = try {
                val c = java.net.URL("https://api.github.com/repos/personal-project-maker/lines/releases/tags/follow-latest").openConnection() as java.net.HttpURLConnection
                c.connectTimeout = 10000; c.readTimeout = 10000
                c.setRequestProperty("Accept", "application/vnd.github+json")
                val body = c.inputStream.use { it.readBytes().toString(Charsets.UTF_8) }
                Regex("Build (\\d+)").find(JSONObject(body).optString("body"))?.groupValues?.get(1)?.toIntOrNull() ?: 0
            } catch (_: Exception) { -1 }
            runOnUiThread {
                when {
                    n > versionCode() -> {
                        updateBuild = n
                        toast("A new version of Lines Follow is ready. Open the Menu to download it.")
                    }
                    manual && n < 0 -> toast("Couldn't check for updates. Are you online?")
                    manual -> toast("You're on the newest version (${versionName()})")
                }
            }
        }
    }

    private fun downloadUpdate() {
        try { startActivity(Intent(Intent.ACTION_VIEW, Uri.parse(APK_URL))) } catch (e: Exception) { toast("Couldn't open the browser") }
        toast("When it's downloaded, open it and tap Update. Your script and progress are kept.")
    }

    private fun setStatus(msg: String, live: Boolean) {
        if (msg != statusText && !msg.startsWith("Downloading")) note("Status: $msg")
        statusText = msg; statusLive = live
        statusView.text = msg
        (dot.background as GradientDrawable).setColor(if (live) OK else MUTED)
        scheduleState()
    }

    private fun applyFont() {
        text.setTextSize(TypedValue.COMPLEX_UNIT_SP, baseSp * fontScale)
    }

    private fun changeFont(delta: Float) {
        fontScale = (fontScale + delta).coerceIn(0.6f, 2.5f)
        prefs.edit().putFloat("fontScale", fontScale).apply()
        applyFont()
        text.post { setPos(p, smooth = false, force = true) }
        scheduleState()
    }

    // ---------------- script ----------------
    private fun loadSavedScript() {
        val raw = prefs.getString(k("script"), null)
        if (raw == null) { showNoScript(); return }
        try {
            useScript(ScriptLoader.parse(raw.toByteArray(Charsets.UTF_8)), prefs.getInt(k("pos"), 0))
        } catch (e: Exception) {
            showNoScript()
        }
    }

    // ---------------- several scripts ----------------
    private fun library(): JSONArray = try { JSONArray(prefs.getString("library", "[]")) } catch (_: Exception) { JSONArray() }

    /** First run with a library: the single script saved so far becomes the first entry. */
    private fun migrateLibrary() {
        if (prefs.contains("library")) { cur = prefs.getString("current", "s1") ?: "s1"; return }
        val e = prefs.edit(); val a = JSONArray()
        val old = prefs.getString("script", null)
        cur = "s1"
        if (old != null) {
            val title = try { JSONObject(old).optString("title", "My script") } catch (_: Exception) { "My script" }
            e.putString("script@s1", old).putInt("pos@s1", prefs.getInt("pos", 0))
                .putString("runs@s1", prefs.getString("runs", "[]")).putString("timing@s1", prefs.getString("timing", "{}"))
                .remove("script").remove("pos").remove("runs").remove("timing")
            a.put(JSONObject().put("id", "s1").put("title", title))
        }
        e.putString("library", a.toString()).putString("current", cur).apply()
    }

    private fun addToLibrary(sc: Script, replaceCurrent: Boolean) {
        val a = library()
        if (!replaceCurrent || a.length() == 0) {
            cur = "s" + System.currentTimeMillis().toString(36)
            a.put(JSONObject().put("id", cur).put("title", sc.title))
        } else {
            for (i in 0 until a.length()) if (a.getJSONObject(i).optString("id") == cur) a.getJSONObject(i).put("title", sc.title)
            prefs.edit().remove(k("runs")).remove(k("timing")).apply()
        }
        prefs.edit().putString("library", a.toString()).putString("current", cur).putString(k("script"), sc.toJson()).putInt(k("pos"), 0).apply()
    }

    private fun switchScript(id: String) {
        if (id == cur) return
        stopListening(); cancelReading(false)
        prefs.edit().putString(k("runs"), runs.toString()).putInt(k("pos"), p).apply()
        cur = id
        prefs.edit().putString("current", cur).apply()
        runs = try { JSONArray(prefs.getString(k("runs"), "[]")) } catch (_: Exception) { JSONArray() }
        timing = try { JSONObject(prefs.getString(k("timing"), "{}") ?: "{}") } catch (_: Exception) { JSONObject() }
        firedFeeds.clear(); lostBuf.clear(); tail.clear(); endGuess(); pauseFedPos = -1; grammarCenter = -100000; lineEnterKey = ""
        loadSavedScript()
        note("Switched script to ${script?.title}")
        toast("Now on: ${script?.title ?: "script"}")
        startListening()
    }

    private fun chooseScript() {
        val a = library()
        if (a.length() == 0) { pickScript(); return }
        val ids = (0 until a.length()).map { a.getJSONObject(it).optString("id") }
        val titles = (0 until a.length()).map { a.getJSONObject(it).optString("title", "Script") }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("Switch script")
            .setSingleChoiceItems(titles, ids.indexOf(cur)) { d, w -> d.dismiss(); switchScript(ids[w]) }
            .setNeutralButton("Remove one") { _, _ -> removeScript() }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun removeScript() {
        val a = library()
        val ids = (0 until a.length()).map { a.getJSONObject(it).optString("id") }
        val titles = (0 until a.length()).map { a.getJSONObject(it).optString("title", "Script") }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("Remove which script?")
            .setItems(titles) { _, w ->
                AlertDialog.Builder(this).setTitle("Remove \"${titles[w]}\"?")
                    .setMessage("Its edits, marks, notes, feeds and progress are removed from this phone. Backups aren't affected.")
                    .setPositiveButton("Remove") { _, _ ->
                        val id = ids[w]
                        val na = JSONArray(); for (i in 0 until a.length()) if (a.getJSONObject(i).optString("id") != id) na.put(a.getJSONObject(i))
                        prefs.edit().putString("library", na.toString()).remove("script@$id").remove("pos@$id").remove("runs@$id").remove("timing@$id").apply()
                        if (id == cur) { if (na.length() > 0) { cur = ""; switchScript(na.getJSONObject(0).optString("id")) } else { cur = "s1"; prefs.edit().putString("current", cur).apply(); stopListening(); showNoScript() } }
                    }.setNegativeButton("Cancel", null).show()
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun showNoScript() {
        script = null
        model = null
        titleView.text = "Lines Follow"
        text.text = "Open the Menu and choose \"Load a script\".\n\nThe same .json file you loaded into Lines works best, because it knows which lines are yours. You can make one from a Word document with \"Make a script\" in the Menu. A Word document or plain text file also loads directly, but then every line is treated as yours."
        text.setTextColor(MUTED)
        setStatus("No script loaded", false)
    }

    private fun pickScript() {
        val i = Intent(Intent.ACTION_OPEN_DOCUMENT)
        i.addCategory(Intent.CATEGORY_OPENABLE)
        i.type = "*/*"
        try { startActivityForResult(i, REQ_FILE) } catch (e: Exception) { toast("Couldn't open the file picker") }
    }

    @Deprecated("Deprecated in Java")
    override fun onActivityResult(requestCode: Int, resultCode: Int, data: Intent?) {
        super.onActivityResult(requestCode, resultCode, data)
        if (resultCode != RESULT_OK) return
        val uri = data?.data ?: return
        when (requestCode) {
            REQ_FILE -> loadFromUri(uri)
            REQ_RESTORE -> restoreFrom(uri)
            REQ_BACKUP_NEW -> {
                try { contentResolver.takePersistableUriPermission(uri, Intent.FLAG_GRANT_READ_URI_PERMISSION or Intent.FLAG_GRANT_WRITE_URI_PERMISSION) } catch (_: Exception) {}
                prefs.edit().putString("backupUri", uri.toString()).apply()
                backupNow(pickIfNeeded = true)
            }
        }
    }

    private fun loadFromUri(uri: Uri) {
        try {
            val bytes = contentResolver.openInputStream(uri)!!.use { it.readBytes() }
            val sc = ScriptLoader.parse(bytes)
            val fm = FollowModel(sc)
            if (fm.units.isEmpty()) { toast("That file didn't have any lines in it"); return }
            val load = { replace: Boolean ->
                stopListening()
                addToLibrary(sc, replace)
                runs = JSONArray(); timing = JSONObject(); firedFeeds.clear(); lostBuf.clear(); grammarCenter = -100000
                useScript(sc, 0)
                saveScript()
                toast("Script loaded: ${sc.title}, ${fm.units.size} lines")
                startListening()
            }
            if (script == null || library().length() == 0) load(false)
            else AlertDialog.Builder(this)
                .setTitle("Load \"${sc.title}\"")
                .setMessage("Add it as another script you can switch to, or replace \"${script?.title}\"?")
                .setPositiveButton("Add as another script") { _, _ -> load(false) }
                .setNeutralButton("Replace") { _, _ -> load(true) }
                .setNegativeButton("Cancel", null)
                .show()
        } catch (e: Exception) {
            toast("Couldn't read that file")
        }
    }

    private fun saveScript() {
        val sc = script ?: return
        prefs.edit().putString(k("script"), sc.toJson()).putInt(k("pos"), p).apply()
        scheduleBackup()
    }

    private fun useScript(sc: Script, pos: Int) {
        script = sc
        val fm = FollowModel(sc)
        model = fm
        text.setTextColor(TEXT)
        render(fm)
        setupScenes(fm)
        p = -1
        text.post { setPos(pos.coerceIn(0, fm.E.size), smooth = false, force = true) }
        broadcastScript()
    }

    private fun render(fm: FollowModel) {
        val sb = SpannableStringBuilder()
        var unitIdx = 0
        val all = ArrayList<DispWord>()
        val anc = ArrayList<IntArray>()
        fun strike(a: Int, b: Int) {
            sb.setSpan(StrikethroughSpan(), a, b, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
            sb.setSpan(ForegroundColorSpan(SKIPPED), a, b, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
        }
        fm.script.scenes.forEachIndexed { si, sc ->
            var anchor = sb.length
            anc.add(intArrayOf(sb.length, si, -1))
            val head = (sc.id + " " + sc.title).trim().uppercase() + (if (sc.pre) " (PRE-RECORDED)" else "") + (if (sc.skip) " (SKIPPED)" else "")
            sb.append(head)
            sb.setSpan(ForegroundColorSpan(if (sc.skip) SKIPPED else ACCENT), anchor, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
            sb.setSpan(RelativeSizeSpan(0.6f), anchor, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
            sb.setSpan(StyleSpan(Typeface.BOLD), anchor, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
            sb.append("\n\n")
            sc.items.forEachIndexed { ii, it ->
                anc.add(intArrayOf(sb.length, si, ii))
                if (it.cue != null) {
                    val cs = sb.length
                    sb.append(it.cue).append(": ").append(it.t)
                    sb.setSpan(ForegroundColorSpan(MUTED), cs, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
                    sb.setSpan(RelativeSizeSpan(0.72f), cs, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
                    sb.setSpan(StyleSpan(Typeface.BOLD), cs, cs + it.cue.length + 1, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
                    if (sc.skip || it.skip) strike(cs, sb.length)
                    appendNote(sb, it.note)
                    sb.append("\n\n")
                    if (anchor < 0) anchor = cs
                } else {
                    val u = fm.units[unitIdx++]
                    u.anchorChar = anchor
                    anchor = -1
                    if (it.readAloud) {
                        val rs = sb.length
                        sb.append("\uD83D\uDD0A ")
                        sb.setSpan(RelativeSizeSpan(0.6f), rs, sb.length - 1, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
                    }
                    if (it.looked > 0) {
                        val ms = sb.length
                        sb.append(if (it.looked > 1) "\u25CF${it.looked} " else "\u25CF ")
                        sb.setSpan(ForegroundColorSpan(LOOKED), ms, sb.length - 1, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
                        sb.setSpan(RelativeSizeSpan(0.6f), ms, sb.length - 1, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
                    }
                    if (editMode && (it.feedZone || sc.feedZone)) {
                        val zs = sb.length
                        sb.append("\uD83D\uDC42 ")
                        sb.setSpan(RelativeSizeSpan(0.55f), zs, sb.length - 1, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
                    }
                    for (d in u.disp) {
                        if (editMode) it.feeds[d.wi]?.let { f ->
                            val fs = sb.length
                            sb.append(if (f.always) "\uD83D\uDD14" else "\uD83D\uDC42")
                            sb.setSpan(RelativeSizeSpan(0.6f), fs, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
                        }
                        d.charStart = sb.length
                        sb.append(d.w)
                        d.charEnd = sb.length
                        if (d.skipped) strike(d.charStart, d.charEnd)
                        it.marks[d.wi]?.let { mk ->
                            val ms = sb.length
                            sb.append(if (mk == "breath") " \u2713" else " //")
                            sb.setSpan(ForegroundColorSpan(MARK), ms, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
                            sb.setSpan(StyleSpan(Typeface.BOLD), ms, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
                        }
                        sb.append(' ')
                        all.add(d)
                    }
                    appendNote(sb, it.note)
                    sb.append("\n\n")
                }
            }
        }
        words = all
        anchors = anc
        text.setText(sb, TextView.BufferType.SPANNABLE)
    }

    private fun appendNote(sb: SpannableStringBuilder, note: String?) {
        if (!showNotes || note.isNullOrBlank()) return
        sb.append("\n")
        val ns = sb.length
        sb.append("Note: ").append(note)
        sb.setSpan(ForegroundColorSpan(MARK), ns, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
        sb.setSpan(RelativeSizeSpan(0.65f), ns, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
        sb.setSpan(StyleSpan(Typeface.ITALIC), ns, sb.length, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
    }

    private fun setupScenes(fm: FollowModel) {
        val labels = ArrayList<String>()
        val starts = ArrayList<Int>()
        fm.script.scenes.forEachIndexed { si, sc ->
            labels.add((sc.id + " " + sc.title).trim() + if (sc.skip) " (skipped)" else "")
            starts.add(fm.posFor(si, 0, 0))
        }
        sceneLabels = labels
        sceneStarts = starts
    }

    private fun jumpToScene() {
        if (sceneLabels.isEmpty()) return
        AlertDialog.Builder(this)
            .setTitle("Jump to scene")
            .setItems(sceneLabels.toTypedArray()) { _, i ->
                tail.clear(); cancelReading(false)
                lastArrival = sceneStarts[i]
                setPos(sceneStarts[i], smooth = false, force = true)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun textSizeDialog() {
        val box = LinearLayout(this)
        box.orientation = LinearLayout.HORIZONTAL
        box.setPadding(dp(20), dp(12), dp(20), dp(4))
        box.addView(button("Smaller") { changeFont(-0.1f) }, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).also { it.marginEnd = dp(8) })
        box.addView(button("Bigger") { changeFont(0.1f) }, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))
        AlertDialog.Builder(this).setTitle("Text size").setView(box).setPositiveButton("Done", null).show()
    }

    private fun wordAtChar(off: Int): DispWord? {
        var lo = 0; var hi = words.size - 1; var ans: DispWord? = null
        while (lo <= hi) {
            val mid = (lo + hi) / 2
            if (words[mid].charStart <= off) { ans = words[mid]; lo = mid + 1 } else hi = mid - 1
        }
        if (ans == null || off > ans.charEnd) return null
        return ans
    }

    private fun anchorAtChar(off: Int): IntArray? {
        var ans: IntArray? = null
        for (a in anchors) { if (a[0] <= off) ans = a else break }
        return ans
    }

    private fun charFor(si: Int, ii: Int, wi: Int): Int? {
        if (ii >= 0 && wi >= 0) words.firstOrNull { it.si == si && it.ii == ii && it.wi == wi }?.let { return it.charStart }
        return anchors.firstOrNull { it[1] == si && it[2] == ii }?.get(0) ?: anchors.firstOrNull { it[1] == si }?.get(0)
    }

    // ---------------- cursor ----------------
    private fun setPos(np0: Int, smooth: Boolean = true, force: Boolean = false, read: Boolean = false) {
        val fm = model ?: return
        val np = np0.coerceIn(0, fm.E.size)
        val moved = np != p
        val old = p
        p = np
        val sp = text.text as? Spannable ?: return
        var now: DispWord? = null
        for (w in words) if (w.from < w.to && w.to > p) { now = w; break }
        val saidEnd = now?.charStart ?: sp.length
        sp.setSpan(saidSpan, 0, saidEnd, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
        if (now != null) {
            sp.setSpan(nowSpan, now.charStart, now.charEnd, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
            sp.setSpan(nowUnderline, now.charStart, now.charEnd, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
        } else {
            sp.removeSpan(nowSpan); sp.removeSpan(nowUnderline)
        }
        applyHiding(sp, now)
        prefs.edit().putInt(k("pos"), p).apply()

        val u = fm.unitAt(minOf(p, fm.E.size - 1))
        if (u != null) {
            val sc = fm.script.scenes[u.sceneIdx]
            titleView.text = (sc.id + " " + sc.title).trim()
        }
        if (p >= fm.E.size) setStatus("End of the script", false)

        var target = now?.charStart ?: sp.length
        if (u != null && p == u.start && u.anchorChar >= 0) target = u.anchorChar
        if (moved || force) scrollToChar(target, smooth)
        if (moved) {
            lastMoveAt = System.currentTimeMillis(); maybeUpdateGrammar()
            if (fm.units.any { it.start == p }) { arrivedAt = lastMoveAt; arrivedPos = p }
        }
        scheduleState()
        if (read && readOn && p != lastArrival) maybeRead()
        // after any reading has started, so a feed at a line's start waits for the other characters
        if (moved) checkAlwaysFeed(old)
    }

    private fun scrollToChar(c: Int, smooth: Boolean) {
        text.post {
            val layout = text.layout ?: return@post
            val line = layout.getLineForOffset(c.coerceIn(0, text.text.length))
            val y = max(0, text.top + text.paddingTop + layout.getLineTop(line) - (scroll.height * 0.3).toInt())
            if (smooth) scroll.smoothScrollTo(0, y) else scroll.scrollTo(0, y)
        }
    }

    /** What sits at the reading line of the screen right now, as (scene, item, word). */
    private fun viewRef(): IntArray? {
        val layout = text.layout ?: return null
        val y = scroll.scrollY + (scroll.height * 0.3).toInt() - text.top - text.paddingTop
        val line = layout.getLineForVertical(max(0, y))
        val off = layout.getLineStart(line)
        val end = layout.getLineEnd(line)
        val w = words.firstOrNull { it.charStart in off until end }
        if (w != null) return intArrayOf(w.si, w.ii, w.wi)
        val a = anchorAtChar(off) ?: return null
        return intArrayOf(a[1], a[2], -1)
    }

    private fun stepLine(dir: Int) {
        val fm = model ?: return
        tail.clear()
        if (fm.E.isEmpty()) return
        val u = fm.unitAt(minOf(p, fm.E.size - 1)) ?: return
        if (dir > 0) {
            var k = u.idx + 1
            while (k < fm.units.size && fm.units[k].start == fm.units[k].end) k++
            cancelReading(false)
            setPos(if (p >= fm.E.size) fm.E.size else if (k < fm.units.size) fm.units[k].start else fm.E.size, read = true)
        } else {
            cancelReading(false)
            if (p > u.start && p < fm.E.size) setPos(u.start)
            else {
                var k = (if (p >= fm.E.size) fm.units.size else u.idx) - 1
                while (k > 0 && fm.units[k].start == fm.units[k].end) k--
                setPos(fm.units[max(0, k)].start)
            }
        }
    }

    private fun heard(raw: String, final: Boolean) {
        val fm = model ?: return
        if (paused) return
        val h = Words.toks(raw.replace("[unk]", " ")).filter { it !in Words.FILLER }
        // a lone "the" or "and" is usually noise, not you
        if (h.isEmpty() || (h.size <= 2 && h.all { it in Words.STOP })) { if (final) uttStart = -1; return }
        if (uttStart < 0) uttStart = p
        val T: List<String>
        if (final) {
            tail.addAll(h)
            while (tail.size > 10) tail.removeAt(0)
            T = ArrayList(tail)
        } else {
            T = (tail.takeLast(4) + h).takeLast(10)
        }
        val np = fm.locate(T, p)
        if (np != null) {
            endGuess()
            setPos(np, read = true)
            lastHeardMoveAt = System.currentTimeMillis()
            noteLineTiming()
        }
        if (!fm.lastMatched) lastMissAt = System.currentTimeMillis()
        if (fm.lastMatched) lostBuf.clear()
        else if (findAgain(fm, h, final)) return
        if (final) note("Heard \"${raw.replace("[unk]", "").trim().take(80)}\" -> word $p")
        if (final) {
            // what you said in this phrase, against the script it covered: learn repeated mishearings
            if (p > uttStart && uttStart >= 0) learn(fm.mishearings(h, uttStart, p))
            uttStart = -1
        }
        // You paused with at most two words of the line left unheard: treat the line as finished,
        // so the next character's line can be read without waiting for a word the phone missed.
        if (final && readOn && readingBlock == 0) {
            val u = fm.unitAt(minOf(p, fm.E.size - 1))
            if (u != null && p > u.start && u.end - p in 1..2) setPos(u.end, read = true)
        }
        if (np == null) return
        fm.unitAt(minOf(p, fm.E.size - 1))?.let { noteRehearsed(it.sceneIdx, 0) }
    }

    // ---------------- editing: skip and change wording ----------------
    private fun showEditMenu(off: Int) {
        val sc = script ?: return
        val w = wordAtChar(off)
        val a = if (w != null) intArrayOf(0, w.si, w.ii) else anchorAtChar(off) ?: return
        val si = a[1]; val ii = a[2]
        val scene = sc.scenes[si]
        val labels = ArrayList<String>(); val actions = ArrayList<() -> Unit>()
        fun add(l: String, f: () -> Unit) { labels.add(l); actions.add(f) }
        if (ii >= 0) {
            val item = scene.items[ii]
            if (w != null) {
                val skipped = w.wi in item.skipWords
                add(if (skipped) "Don't skip \"${w.w}\"" else "Skip the word \"${w.w}\"") { edit("skipWord", si, ii, w.wi, !skipped, null) }
                add("Start following from here") { model?.let { m -> tail.clear(); setPos(m.posFor(si, ii, w.wi)) } }
                val mk = item.marks[w.wi]
                if (mk != "pause") add("Add a pause mark after \"${w.w}\"") { setMark(si, ii, w.wi, "pause") }
                if (mk != "breath") add("Add a breath mark after \"${w.w}\"") { setMark(si, ii, w.wi, "breath") }
                if (mk != null) add("Remove the mark after \"${w.w}\"") { setMark(si, ii, w.wi, "") }
                val fp = item.feeds[w.wi]
                add((if (fp?.always == true) "Change: " else "") + "Always feed me at \"${w.w}\"") { askFeed(si, ii, w.wi, true) }
                add((if (fp != null && !fp.always) "Change: " else "") + "Feed me at \"${w.w}\" if I pause") { askFeed(si, ii, w.wi, false) }
                if (fp != null) add("Remove the feed at \"${w.w}\"") { setFeed(si, ii, w.wi, null) }
            }
            add(if (item.skip) "Don't skip this line" else "Skip this line") { edit("skipItem", si, ii, -1, !item.skip, null) }
            if (item.cue == null) add(if (item.readAloud) "Stop reading this line for me" else "Read this line aloud for me") { edit("readAloud", si, ii, -1, !item.readAloud, null) }
            add("Change the wording") { askWording(si, ii) }
            if (item.cue == null && w == null) {
                val f0 = item.feeds[0]
                add(if (f0?.always == true) "Change the feed at the start of this line" else "Always feed me the start of this line") { askFeed(si, ii, 0, true) }
                if (f0 != null) add("Remove the feed at the start of this line") { setFeed(si, ii, 0, null) }
            }
            if (item.cue == null) add(if (item.feedZone) "Stop feeding me if I pause in this line" else "Feed me if I pause in this line") { setFeedZone(si, ii, !item.feedZone) }
            add(if (item.note.isNullOrBlank()) "Add a note" else "Change the note") { askNote(si, ii) }
            if (!item.note.isNullOrBlank()) add("Delete the note") { setNote(si, ii, "") }
            if (item.looked > 0) add("Clear the \"looked\" mark (${item.looked})") { setLooked(si, ii, 0) }
            if (item.orig != null) add("Put back the original wording") { edit("restore", si, ii, -1, true, null) }
        }
        add(if (scene.feedZone) "Stop feeding me if I pause in this scene" else "Feed me if I pause anywhere in this scene") { setFeedZone(si, -1, !scene.feedZone) }
        add(if (scene.skip) "Don't skip this scene" else "Skip this whole scene") { edit("skipScene", si, -1, -1, !scene.skip, null) }
        AlertDialog.Builder(this)
            .setTitle(if (ii >= 0) shorten(scene.items[ii].t) else (scene.id + " " + scene.title).trim())
            .setItems(labels.toTypedArray()) { _, which -> actions[which]() }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun shorten(s: String) = if (s.length > 70) s.take(67) + "..." else s

    private fun askWording(si: Int, ii: Int) {
        val item = script?.scenes?.getOrNull(si)?.items?.getOrNull(ii) ?: return
        val box = EditText(this)
        box.setText(item.t)
        box.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_MULTI_LINE or InputType.TYPE_TEXT_FLAG_CAP_SENTENCES
        box.setSelection(item.t.length)
        val wrap = LinearLayout(this); wrap.setPadding(dp(20), dp(8), dp(20), 0); wrap.addView(box, LinearLayout.LayoutParams(-1, -2))
        AlertDialog.Builder(this)
            .setTitle("Change the wording")
            .setView(wrap)
            .setPositiveButton("Save") { _, _ ->
                val t = box.text.toString().replace(Regex("\\s+"), " ").trim()
                if (t.isNotEmpty() && t != item.t) edit("text", si, ii, -1, true, t)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    // ---------------- tapping to jump ----------------
    private fun tapToJump(off: Int) {
        val fm = model ?: return
        val sc = script ?: return
        tail.clear()
        lostBuf.clear()
        cancelReading(false)
        val w = wordAtChar(off)
        val a = if (w != null) intArrayOf(0, w.si, w.ii) else anchorAtChar(off) ?: return
        val si = a[1]; val ii = a[2]
        val item = if (ii >= 0) sc.scenes[si].items[ii] else null
        if (item?.cue != null) { tapCue(si, ii); return }
        val np = fm.posFor(si, max(0, ii), 0)   // start of the line, or of the scene
        lastArrival = np
        setPos(np, force = true)
    }

    // ---------------- reading lines aloud ----------------
    private val ME = "(me)"

    private fun initTts() {
        try { tts?.shutdown() } catch (_: Exception) {}
        ttsReady = false
        tts = TextToSpeech(this) { st ->
            if (st != TextToSpeech.SUCCESS) runOnUiThread { if (readOn) setStatus("Couldn't start the phone's text-to-speech", false) }
            if (st == TextToSpeech.SUCCESS) {
                ttsReady = true
                try {
                    val r = tts?.setLanguage(Locale.UK) ?: 0
                    if (r < 0) tts?.setLanguage(Locale.US)
                } catch (_: Exception) {}
                tts?.setOnUtteranceProgressListener(object : UtteranceProgressListener() {
                    override fun onStart(utteranceId: String?) {}
                    override fun onDone(utteranceId: String?) { if (utteranceId?.endsWith("-end") == true) runOnUiThread { blockDone(utteranceId) } }
                    @Deprecated("Deprecated in Java")
                    override fun onError(utteranceId: String?) { if (utteranceId?.endsWith("-end") == true) runOnUiThread { blockDone(utteranceId) } }
                })
            }
        }
    }

    private fun setReadOn(on: Boolean) {
        readOn = on
        prefs.edit().putBoolean("readOn", on).apply()
        if (!on) cancelReading(true)
        if (on && !ttsReady) { toast("The phone's voices aren't ready yet. If this keeps happening, check Android Settings, then Text-to-speech."); initTts() }
        else toast(if (on) "Reading other characters aloud" else "Stopped reading other characters")
        lastArrival = -1
        if (on) maybeRead() else lastArrival = p
        scheduleState()
    }

    private fun flatItems(): List<IntArray> {
        val out = ArrayList<IntArray>()
        script?.scenes?.forEachIndexed { si, s -> s.items.indices.forEach { ii -> out.add(intArrayOf(si, ii)) } }
        return out
    }

    private fun unitOf(si: Int, ii: Int): LineUnit? = model?.units?.firstOrNull { it.sceneIdx == si && it.itemIdx == ii }
    private fun isSpoken(si: Int, ii: Int): Boolean { val u = unitOf(si, ii); return u != null && u.end > u.start }

    /** Other characters' lines between two places in the script, leaving out skipped ones. */
    private fun cuesBetween(from: Int, until: Int, flat: List<IntArray>): ArrayList<Pair<String, String>> {
        val sc = script ?: return ArrayList()
        val out = ArrayList<Pair<String, String>>()
        for (k in max(0, from) until minOf(until, flat.size)) {
            val scene = sc.scenes[flat[k][0]]; val it = scene.items[flat[k][1]]
            if (it.cue != null && !it.skip && !scene.skip && it.t.isNotBlank()) out.add(it.cue to it.t)
        }
        return out
    }

    /** You've just reached the start of one of your lines (or the end): read what comes before it. */
    private fun maybeRead() {
        val fm = model ?: return
        val sc = script ?: return
        lastArrival = p
        val u = fm.units.firstOrNull { it.start == p && it.end > it.start }
        if (u == null && p != fm.E.size) return
        val flat = flatItems()
        val fu = if (u != null) flat.indexOfFirst { it[0] == u.sceneIdx && it[1] == u.itemIdx } else flat.size
        var fp = -1
        for (k in fu - 1 downTo 0) { val it = sc.scenes[flat[k][0]].items[flat[k][1]]; if (it.cue == null && isSpoken(flat[k][0], flat[k][1])) { fp = k; break } }
        val parts = cuesBetween(fp + 1, fu, flat)
        var after = -1
        if (u != null) { val it = sc.scenes[u.sceneIdx].items[u.itemIdx]; if (it.readAloud) { parts.add(ME to it.t); after = u.end } }
        if (parts.isEmpty()) return
        val firstAnchor = if (fp + 1 < flat.size) charFor(flat[fp + 1][0], flat[fp + 1][1], -1) ?: -1 else -1
        speakBlock(parts, firstAnchor, after, markWaitBefore(fp, flat))
    }

    /** A tap on another character's line: go there and read from it. */
    private fun tapCue(si: Int, ii: Int) {
        val fm = model ?: return
        val sc = script ?: return
        val flat = flatItems()
        val k = flat.indexOfFirst { it[0] == si && it[1] == ii }
        if (k < 0) return
        var fu = flat.size
        for (j in k until flat.size) { val it = sc.scenes[flat[j][0]].items[flat[j][1]]; if (it.cue == null && isSpoken(flat[j][0], flat[j][1])) { fu = j; break } }
        val target = if (fu < flat.size) fm.posFor(flat[fu][0], flat[fu][1], 0) else fm.E.size
        lastArrival = target
        setPos(target, smooth = false)
        val anchor = charFor(si, ii, -1) ?: -1
        if (!readOn) { if (anchor >= 0) scrollToChar(anchor, true); return }
        val parts = cuesBetween(k, fu, flat)
        var after = -1
        if (fu < flat.size) { val it = sc.scenes[flat[fu][0]].items[flat[fu][1]]; if (it.readAloud) { parts.add(ME to it.t); after = unitOf(flat[fu][0], flat[fu][1])?.end ?: -1 } }
        speakBlock(parts, anchor, after)
    }

    private fun speakBlock(parts: List<Pair<String, String>>, anchorChar: Int, after: Int, leadMs: Long = 0L) {
        val t = tts
        if (!ttsReady || t == null || parts.isEmpty()) {
            if (parts.isNotEmpty()) setStatus("Couldn't read aloud: the phone's text-to-speech isn't working", false)
            if (after >= 0) setPos(after, read = true)
            return
        }
        stopListening()
        t.stop()
        val id = ++blockCounter
        readingBlock = id
        blockStartedAt = System.currentTimeMillis()
        afterReadPos = after
        val rate = prefs.getFloat("rate", 1f)
        val gap = prefs.getInt("gap", 500).toLong()
        if (leadMs > 0) t.playSilentUtterance(leadMs, TextToSpeech.QUEUE_ADD, "b$id-lead")
        parts.forEachIndexed { i, (who, words) ->
            if (gap > 0) t.playSilentUtterance(gap, TextToSpeech.QUEUE_ADD, "b$id-gap$i")
            voiceFor(who)?.let { v -> try { t.setVoice(v) } catch (_: Exception) {} }
            t.setPitch(pitchFor(who))
            t.setSpeechRate(rate)
            t.speak(words, TextToSpeech.QUEUE_ADD, null, if (i == parts.size - 1) "b$id-end" else "b$id-$i")
        }
        val who = parts.first().first
        setStatus(if (who == ME) "Reading your line for you..." else "Reading ${who}'s line...", false)
        if (anchorChar >= 0) scrollToChar(anchorChar, true)
    }

    private fun blockDone(uid: String) {
        if (readingBlock == 0 || !uid.startsWith("b$readingBlock-")) return
        readingBlock = 0
        lastMoveAt = System.currentTimeMillis()
        handler.post { checkAlwaysFeed(p) }
        val a = afterReadPos
        afterReadPos = -1
        if (a >= 0) setPos(a, read = true)
        if (readingBlock == 0) startListening()
    }

    /** Stops reading (if it is) and goes back to listening unless asked not to. */
    private fun cancelReading(resume: Boolean) {
        if (readingBlock == 0) return
        readingBlock = 0
        afterReadPos = -1
        try { tts?.stop() } catch (_: Exception) {}
        // Listen again once whatever caused the cancel has finished (it may start a new reading first).
        handler.post { startListening() }
    }

    private fun voices(): List<Voice> = try {
        tts?.voices?.filter {
            it.locale.language == "en" && !it.isNetworkConnectionRequired &&
                it.features?.contains(TextToSpeech.Engine.KEY_FEATURE_NOT_INSTALLED) != true
        }?.sortedBy { it.name } ?: emptyList()
    } catch (e: Exception) { emptyList() }

    private fun characters(): List<String> {
        val out = LinkedHashSet<String>()
        script?.scenes?.forEach { s -> s.items.forEach { it.cue?.let { c -> out.add(c) } } }
        return out.toList()
    }

    private val PITCHES = floatArrayOf(1.0f, 0.85f, 1.15f, 0.95f, 1.08f)
    private val PITCH_NAMES = arrayOf("normal", "lower", "higher")
    private val PITCH_VALUES = floatArrayOf(1.0f, 0.82f, 1.18f)

    private fun voiceFor(who: String): Voice? {
        val vs = voices()
        if (vs.isEmpty()) return null
        prefs.getString("voice:$who", null)?.let { n -> vs.firstOrNull { it.name == n }?.let { return it } }
        val i = if (who == ME) 0 else characters().indexOf(who) + 1
        return vs[max(0, i) % vs.size]
    }

    private fun pitchFor(who: String): Float {
        val saved = prefs.getFloat("pitch:$who", -1f)
        if (saved > 0) return saved
        val i = if (who == ME) 0 else characters().indexOf(who) + 1
        return PITCHES[max(0, i) % PITCHES.size]
    }

    private fun readingSettings() {
        val rate = prefs.getFloat("rate", 1f)
        val gap = prefs.getInt("gap", 500)
        val items = arrayOf(
            (if (readOn) "Turn off" else "Turn on") + " reading other characters",
            "Speed: " + when { rate < 0.8f -> "slow"; rate < 0.95f -> "a bit slow"; rate < 1.1f -> "normal"; rate < 1.3f -> "a bit fast"; else -> "fast" },
            "Pause before each line: " + if (gap == 0) "none" else "${gap / 1000.0} seconds",
            "Choose a voice for each character",
            "Voice for lines read for me",
            "Test the voices")
        AlertDialog.Builder(this)
            .setTitle("Reading aloud")
            .setItems(items) { _, which ->
                when (which) {
                    0 -> setReadOn(!readOn)
                    1 -> pick("Speed", arrayOf("Slow", "A bit slow", "Normal", "A bit fast", "Fast")) { i ->
                        prefs.edit().putFloat("rate", floatArrayOf(0.7f, 0.85f, 1f, 1.2f, 1.45f)[i]).apply(); readingSettings() }
                    2 -> pick("Pause before each line", arrayOf("None", "Half a second", "1 second", "2 seconds", "3 seconds")) { i ->
                        prefs.edit().putInt("gap", intArrayOf(0, 500, 1000, 2000, 3000)[i]).apply(); readingSettings() }
                    3 -> { val cs = characters(); if (cs.isEmpty()) toast("There are no other characters in this script")
                        else pick("Whose voice?", cs.toTypedArray()) { i -> chooseVoice(cs[i]) } }
                    4 -> chooseVoice(ME)
                    5 -> { val parts = characters().take(4).map { it to "This is how $it will sound." }.toMutableList()
                        parts.add(ME to "And this is how your lines will sound when I read them for you.")
                        speakBlock(parts, -1, -1) }
                }
            }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun pick(title: String, options: Array<String>, then: (Int) -> Unit) {
        AlertDialog.Builder(this).setTitle(title).setItems(options) { _, w -> then(w) }.setNegativeButton("Cancel", null).show()
    }

    private fun chooseVoice(who: String) {
        val vs = voices()
        if (vs.isEmpty()) { toast("No offline English voices found. You can add them in Android Settings, under Text-to-speech."); return }
        val labels = ArrayList<String>(); val pairs = ArrayList<Pair<Voice, Int>>()
        vs.forEachIndexed { i, v ->
            val where = v.locale.displayCountry.ifBlank { v.locale.displayLanguage }
            for (pi in PITCH_NAMES.indices) { labels.add("Voice ${i + 1} ($where), ${PITCH_NAMES[pi]}"); pairs.add(v to pi) }
        }
        val name = if (who == ME) "your lines" else who
        pick("Voice for $name", labels.toTypedArray()) { i ->
            val (v, pi) = pairs[i]
            prefs.edit().putString("voice:$who", v.name).putFloat("pitch:$who", PITCH_VALUES[pi]).apply()
            speakBlock(listOf(who to "This is how ${if (who == ME) "your lines" else who} will sound."), -1, -1)
        }
    }

    // ---------------- marks and notes ----------------
    private fun setMark(si: Int, ii: Int, wi: Int, kind: String) {
        if (locked) { toast("The script is locked for performance"); return }
        val item = script?.scenes?.getOrNull(si)?.items?.getOrNull(ii) ?: return
        if (kind == "pause" || kind == "breath") item.marks[wi] = kind else item.marks.remove(wi)
        redrawKeepingPlace()
    }

    private fun setNote(si: Int, ii: Int, note: String) {
        if (locked) { toast("The script is locked for performance"); return }
        val item = script?.scenes?.getOrNull(si)?.items?.getOrNull(ii) ?: return
        item.note = note.trim().ifBlank { null }
        redrawKeepingPlace()
    }

    private fun askNote(si: Int, ii: Int) {
        val item = script?.scenes?.getOrNull(si)?.items?.getOrNull(ii) ?: return
        val box = EditText(this)
        box.setText(item.note ?: "")
        box.hint = "For example: turn to face the panel"
        box.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_MULTI_LINE or InputType.TYPE_TEXT_FLAG_CAP_SENTENCES
        val wrap = LinearLayout(this); wrap.setPadding(dp(20), dp(8), dp(20), 0); wrap.addView(box, LinearLayout.LayoutParams(-1, -2))
        AlertDialog.Builder(this)
            .setTitle("Note on this line")
            .setView(wrap)
            .setPositiveButton("Save") { _, _ -> setNote(si, ii, box.text.toString()) }
            .setNegativeButton("Cancel", null)
            .show()
        if (!showNotes) toast("Notes are hidden. Turn on \"Show notes\" in the Menu to see them.")
    }

    /** How long to wait before reading the next character, if your line ends on a mark. */
    private fun markWaitBefore(flatIdx: Int, flat: List<IntArray>): Long {
        if (flatIdx < 0 || flatIdx >= flat.size) return 0L
        val item = script?.scenes?.getOrNull(flat[flatIdx][0])?.items?.getOrNull(flat[flatIdx][1]) ?: return 0L
        if (item.cue != null) return 0L
        val last = item.words().size - 1
        return when (item.marks[last]) { "pause" -> 2000L; "breath" -> 1000L; else -> 0L }
    }

    // ---------------- feeding lines into your hearing aid ----------------
    /** Shows the last few words heard, so you can tell the microphone is working. */
    private fun showHeard(t: String) {
        if (readingBlock != 0 || statusText.startsWith("Feed")) return
        val ws = t.replace("[unk]", " ").trim().split(Regex("\\s+")).takeLast(4).joinToString(" ")
        if (ws.isNotEmpty()) { statusView.text = "Listening. Heard: \"$ws\""; statusText = statusView.text.toString() }
    }

    private fun realWords(t: String): Boolean {
        val ws = Words.toks(t.replace("[unk]", " "))
        return ws.size >= 3 || ws.any { it !in Words.STOP }
    }

    /** Only speak feeds privately: a hearing aid, Bluetooth earpiece or earphones. Never the phone's speaker. */
    private fun privateAudioConnected(): Boolean {
        return try {
            val am = getSystemService(AUDIO_SERVICE) as AudioManager
            val ok = mutableSetOf(AudioDeviceInfo.TYPE_BLUETOOTH_A2DP, AudioDeviceInfo.TYPE_BLUETOOTH_SCO,
                AudioDeviceInfo.TYPE_WIRED_HEADPHONES, AudioDeviceInfo.TYPE_WIRED_HEADSET, AudioDeviceInfo.TYPE_USB_HEADSET)
            if (Build.VERSION.SDK_INT >= 28) ok.add(AudioDeviceInfo.TYPE_HEARING_AID)
            if (Build.VERSION.SDK_INT >= 31) ok.add(AudioDeviceInfo.TYPE_BLE_HEADSET)
            am.getDevices(AudioManager.GET_DEVICES_OUTPUTS).any { it.type in ok }
        } catch (e: Exception) { false }
    }

    private fun nowWord(): DispWord? { for (w in words) if (w.from < w.to && w.to > p) return w; return null }

    /** The next five words from where you are. */
    private fun nextWords(n: Int = 5, fromPos: Int = -1): String {
        val start = if (fromPos >= 0) words.indexOfFirst { it.from >= fromPos && it.from < it.to }.takeIf { it >= 0 } ?: return ""
            else { val now = nowWord() ?: return ""; words.indexOf(now) }
        val out = ArrayList<String>()
        var i = start
        while (i < words.size && out.size < n) { if (!words[i].skipped) out.add(words[i].w); i++ }
        return out.joinToString(" ")
    }

    private fun itemOf(w: DispWord): Item? = script?.scenes?.getOrNull(w.si)?.items?.getOrNull(w.ii)

    /** An always-feed in the script: where it is, the line it's in, and what to say. */
    private class FeedRef(val key: String, val pos: Int, val lineStart: Int, val lead: Int, val text: String?)

    private fun alwaysFeeds(): List<FeedRef> {
        val fm = model ?: return emptyList()
        val out = ArrayList<FeedRef>()
        for (u in fm.units) {
            val item = script?.scenes?.getOrNull(u.sceneIdx)?.items?.getOrNull(u.itemIdx) ?: continue
            if (item.feeds.isEmpty()) continue
            val firstWi = u.disp.firstOrNull { it.from < it.to }?.wi ?: continue
            for (d in u.disp) {
                val f = item.feeds[d.wi] ?: continue
                if (!f.always) continue
                // feeds near the start of a line wait for the line; others come 2 words early
                val lead = if (d.wi - firstWi <= 1) 0 else 2
                val pos = if (d.from < d.to) d.from else (u.disp.firstOrNull { it.wi > d.wi && it.from < it.to }?.from ?: u.end)
                out.add(FeedRef("${u.sceneIdx}.${u.itemIdx}.${d.wi}", pos, u.start, lead, f.text))
            }
        }
        return out
    }

    private fun fireFeed(f: FeedRef) {
        firedFeeds[f.key] = f.pos
        note("Always-feed given at word ${f.pos} (you were at $p)")
        speakFeed(f.text ?: nextWords(fromPos = f.pos), countAsLook = false)
    }

    /**
     * Always-feeds: 2 words before the word (or as the line starts), or straight away if your place
     * jumped just past it. Each fires once per pass; going back before it re-arms it.
     */
    private fun checkAlwaysFeed(old: Int) {
        if (old < 0) return   // the app just opened or the script was redrawn: not you arriving
        if (p < old) firedFeeds.entries.removeAll { it.value > p }
        if (readingBlock != 0) return
        for (f in alwaysFeeds()) {
            if (firedFeeds.containsKey(f.key)) continue
            val from = max(f.lineStart, f.pos - f.lead)
            when {
                p in from..(f.pos + 2) -> { fireFeed(f); return }
                p > f.pos + 2 && old < from -> firedFeeds[f.key] = f.pos   // jumped well past: stay quiet
            }
        }
    }

    /** Backup: within 6 words of an always-feed and following has stopped for 1.5 seconds. */
    private fun stalledBeforeFeed(now: Long): Boolean {
        if (now - lastMoveAt < 1500) return false
        for (f in alwaysFeeds()) {
            if (firedFeeds.containsKey(f.key)) continue
            if (p in max(f.lineStart, f.pos - 6)..(f.pos + 2)) { fireFeed(f); return true }
        }
        return false
    }

    /** Pause feeds: in a pause area, or at a pause feed point, after 4 seconds without progress or words. */
    private val pauseWatch = object : Runnable {
        override fun run() {
            handler.postDelayed(this, 250)
            val now = System.currentTimeMillis()
            guessTick(now)
            updateLight(now)
            // Near the end of your line and quiet for a second: count the line as finished,
            // so the next character's line is read even if the last word wasn't recognised.
            if (readOn && !paused && speech != null && readingBlock == 0) {
                val fm = model
                val u = if (fm != null) fm.unitAt(minOf(p, fm.E.size - 1)) else null
                if (fm != null && u != null && p > u.start && u.end - p in 1..3 && now - max(lastMoveAt, lastVoiceAt) >= 1000) {
                    note("Line end assumed after a pause (${u.end - p} words unheard)")
                    setPos(u.end, read = true)
                    return
                }
            }
            if (!paused && speech != null && readingBlock == 0 && script != null && stalledBeforeFeed(now)) return
            if (paused || speech == null || readingBlock != 0 || script == null || p == pauseFedPos) return
            if (now - max(lastMoveAt, lastVoiceAt) < FEED_PAUSE_MS) return
            val w = nowWord() ?: return
            val item = itemOf(w) ?: return
            val scene = script?.scenes?.getOrNull(w.si) ?: return
            val point = item.feeds[w.wi]?.takeIf { !it.always && w.from == p }
            if (point == null && !item.feedZone && !scene.feedZone) return
            pauseFedPos = p
            speakFeed(point?.text ?: nextWords(), countAsLook = true)
        }
    }

    /** A feed asked for from the remote page. */
    private fun feedNow(manual: Boolean) {
        val w = nowWord() ?: return
        val f = itemOf(w)?.feeds?.get(w.wi)?.takeIf { w.from == p }
        speakFeed(f?.text ?: nextWords(), countAsLook = manual)
    }

    private fun speakFeed(words0: String, countAsLook: Boolean) {
        if (training) return
        val text = words0.trim()
        if (text.isEmpty()) return
        if (countAsLook) {
            val w = nowWord()
            if (w != null) { val item = itemOf(w); if (item != null) { item.looked++; item.lookedAt = System.currentTimeMillis(); noteRehearsed(w.si, 1); redrawKeepingPlace() } }
        }
        lastMoveAt = System.currentTimeMillis()
        val t = tts
        if (!privateAudioConnected()) { setStatus("Feed: $text  (not spoken: no hearing aid or earphones connected)", speech != null); return }
        if (!ttsReady || t == null) { setStatus("Feed: $text  (the phone's voice isn't ready)", speech != null); return }
        setStatus("Feed: $text", speech != null)
        voiceFor(ME)?.let { v -> try { t.setVoice(v) } catch (_: Exception) {} }
        t.setPitch(pitchFor(ME))
        t.setSpeechRate(prefs.getFloat("rate", 1f) * 1.1f)
        t.speak(text, TextToSpeech.QUEUE_ADD, null, "feed-${++feedCounter}")
    }

    private fun setFeed(si: Int, ii: Int, wi: Int, f: Feed?) {
        if (locked) { toast("The script is locked for performance"); return }
        val item = script?.scenes?.getOrNull(si)?.items?.getOrNull(ii) ?: return
        if (item.cue != null || wi < 0) return
        if (f == null) item.feeds.remove(wi) else item.feeds[wi] = f
        firedFeeds.clear(); pauseFedPos = -1
        redrawKeepingPlace()
    }

    private fun setFeedZone(si: Int, ii: Int, on: Boolean) {
        if (locked) { toast("The script is locked for performance"); return }
        val scene = script?.scenes?.getOrNull(si) ?: return
        if (ii < 0) scene.feedZone = on else scene.items.getOrNull(ii)?.feedZone = on
        redrawKeepingPlace()
    }

    private fun askFeed(si: Int, ii: Int, wi: Int, always: Boolean) {
        val item = script?.scenes?.getOrNull(si)?.items?.getOrNull(ii) ?: return
        val old = item.feeds[wi]
        val box = LinearLayout(this)
        box.orientation = LinearLayout.VERTICAL
        box.setPadding(dp(20), dp(8), dp(20), 0)
        val hint = TextView(this)
        hint.text = (if (always) "Every time you reach this word, it says this into your ear, pause or not."
            else "If you pause here for 4 seconds, it says this into your ear.") +
            "\n\nType your own words, or leave it empty to hear the next 5 words of the script."
        hint.setTextColor(MUTED); hint.setTextSize(TypedValue.COMPLEX_UNIT_SP, 14f)
        box.addView(hint)
        val et = EditText(this)
        et.setText(old?.text ?: "")
        et.hint = "Next 5 words"
        et.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_CAP_SENTENCES
        box.addView(et, LinearLayout.LayoutParams(-1, -2))
        val word = item.words().getOrNull(wi) ?: ""
        AlertDialog.Builder(this)
            .setTitle(if (always) "Always feed me at \"$word\"" else "Feed me at \"$word\" if I pause")
            .setView(box)
            .setPositiveButton("Save") { _, _ -> setFeed(si, ii, wi, Feed(et.text.toString().trim().ifBlank { null }, always)) }
            .setNegativeButton("Cancel", null)
            .show()
    }

    // ---------------- lock for performance ----------------
    private fun setLocked(on: Boolean) {
        locked = on
        prefs.edit().putBoolean("locked", on).apply()
        if (on) setEditMode(false)
        applyLock()
        toast(if (on) "Locked. Tap \"Locked\" at the top to unlock." else "Unlocked")
        scheduleState()
    }

    private fun applyLock() {
        modeRow.visibility = if (locked) View.GONE else View.VISIBLE
        menuBtn.text = if (locked) "Locked" else "Menu"
        menuBtn.contentDescription = if (locked) "Locked for performance. Tap to unlock" else "Menu"
    }

    private fun confirmUnlock() {
        AlertDialog.Builder(this)
            .setTitle("Unlock the script?")
            .setMessage("Editing and the Menu come back.")
            .setPositiveButton("Unlock") { _, _ -> setLocked(false) }
            .setNegativeButton("Stay locked", null)
            .show()
    }

    // ---------------- run timer ----------------
    private val ticker = object : Runnable {
        override fun run() {
            handler.postDelayed(this, 1000)
            watchdog()
            if (script == null || paused || training || (speech == null && readingBlock == 0)) { showTimer(); return }
            val fm = model ?: return
            val r = currentRun()
            r.put("secs", r.optInt("secs", 0) + 1)
            fm.unitAt(minOf(p, fm.E.size - 1))?.let { u ->
                val st = r.optJSONObject("sceneSecs") ?: JSONObject().also { r.put("sceneSecs", it) }
                val k = sceneKey(u.sceneIdx)
                st.put(k, st.optInt(k, 0) + 1)
                val scs = r.optJSONObject("scenes") ?: JSONObject().also { r.put("scenes", it) }
                if (!scs.has(k)) scs.put(k, 0)
            }
            r.put("end", System.currentTimeMillis())
            val now = System.currentTimeMillis()
            if (now - runsSavedAt > 10000) { prefs.edit().putString(k("runs"), runs.toString()).apply(); runsSavedAt = now; scheduleBackup() }
            showTimer()
        }
    }

    /** Puts things right if listening has stopped when it shouldn't have. */
    private fun watchdog() {
        val now = System.currentTimeMillis()
        if (readingBlock != 0) {
            val speaking = try { tts?.isSpeaking == true } catch (_: Exception) { false }
            if ((!speaking && now - blockStartedAt > 4000) || now - blockStartedAt > 120000) blockDone("b$readingBlock-end")
            return
        }
        if (!paused && visible && model != null && speech == null && hasMic() && !starting &&
            (engine == "android" || (engine == "vosk" && voskModel != null) || (sherpa != null && sherpaFor == specFor(engine)?.dir))) startListening()
    }

    private fun clock(secs: Int): String = if (secs >= 3600) "%d:%02d:%02d".format(secs / 3600, secs / 60 % 60, secs % 60) else "%d:%02d".format(secs / 60, secs % 60)

    private fun showTimer() {
        val last = if (runs.length() > 0) runs.optJSONObject(runs.length() - 1) else null
        timerView.text = if (last == null) "" else clock(last.optInt("secs", 0))
    }

    // ---------------- backup to Google Drive (or anywhere) ----------------
    private fun backupMenuLabel(): String {
        val at = prefs.getLong("backupAt", 0L)
        if (prefs.getString("backupUri", null) == null) return "Back up to Google Drive"
        if (prefs.getBoolean("backupFailed", false)) return "Back up now (last backup failed)"
        val mins = (System.currentTimeMillis() - at) / 60000
        return "Back up now (last: " + when { at == 0L -> "never"; mins < 1 -> "just now"; mins < 60 -> "$mins min ago"; mins < 1440 -> "${mins / 60} hours ago"; else -> "${mins / 1440} days ago" } + ")"
    }

    private fun backupJson(): String {
        val o = JSONObject()
        o.put("app", "LinesFollow"); o.put("version", 1); o.put("savedAt", System.currentTimeMillis())
        script?.let { o.put("script", JSONObject(it.toJson())) }
        o.put("pos", p)
        o.put("runs", runs)
        prefs.edit().putString(k("runs"), runs.toString()).putInt(k("pos"), p).apply()
        val lib = JSONArray()
        val a = library()
        for (i in 0 until a.length()) {
            val id = a.getJSONObject(i).optString("id")
            val one = JSONObject().put("id", id).put("title", a.getJSONObject(i).optString("title"))
            prefs.getString("script@$id", null)?.let { one.put("script", JSONObject(it)) }
            one.put("pos", prefs.getInt("pos@$id", 0))
            one.put("runs", try { JSONArray(prefs.getString("runs@$id", "[]")) } catch (_: Exception) { JSONArray() })
            one.put("timing", try { JSONObject(prefs.getString("timing@$id", "{}") ?: "{}") } catch (_: Exception) { JSONObject() })
            lib.put(one)
        }
        o.put("library", lib)
        o.put("current", cur)
        val settings = JSONObject()
        for ((k, v) in prefs.all) {
            if (k in setOf("script", "runs", "pos", "room", "key", "shareLocal", "shareOnline", "sentLink", "backupUri", "backupAt", "backupFailed", "library", "current")) continue
            if (k.contains('@')) continue
            when (v) { is Boolean, is Int, is Long, is Float, is String -> settings.put(k, v) }
        }
        o.put("settings", settings)
        return o.toString()
    }

    private val backupTask = Runnable { backupNow(pickIfNeeded = false) }
    private fun scheduleBackup() {
        if (prefs.getString("backupUri", null) == null) return
        handler.removeCallbacks(backupTask)
        handler.postDelayed(backupTask, 60000)
    }

    private fun backupNow(pickIfNeeded: Boolean) {
        val uriS = prefs.getString("backupUri", null)
        if (uriS == null) {
            if (!pickIfNeeded) return
            toast("Choose Google Drive in the list, then a folder, and save. After that it updates by itself.")
            val i = Intent(Intent.ACTION_CREATE_DOCUMENT)
            i.addCategory(Intent.CATEGORY_OPENABLE)
            i.type = "application/json"
            i.putExtra(Intent.EXTRA_TITLE, "Lines Follow backup.json")
            try { startActivityForResult(i, REQ_BACKUP_NEW) } catch (e: Exception) { toast("Couldn't open the file picker") }
            return
        }
        val data = backupJson().toByteArray(Charsets.UTF_8)
        val uri = Uri.parse(uriS)
        thread {
            var ok = false
            for (mode in arrayOf("wt", "rwt", "w")) {
                try { contentResolver.openOutputStream(uri, mode)?.use { it.write(data) }; ok = true; break } catch (_: Exception) {}
            }
            runOnUiThread {
                prefs.edit().putBoolean("backupFailed", !ok).apply { if (ok) putLong("backupAt", System.currentTimeMillis()) }.apply()
                if (pickIfNeeded) toast(if (ok) "Backed up" else "Backup failed. Check you're online, or choose \"Back up\" again.")
            }
        }
    }

    private fun pickRestore() {
        val i = Intent(Intent.ACTION_OPEN_DOCUMENT)
        i.addCategory(Intent.CATEGORY_OPENABLE)
        i.type = "*/*"
        try { startActivityForResult(i, REQ_RESTORE) } catch (e: Exception) { toast("Couldn't open the file picker") }
    }

    private fun restoreFrom(uri: Uri) {
        try {
            val o = JSONObject(String(contentResolver.openInputStream(uri)!!.use { it.readBytes() }, Charsets.UTF_8))
            if (o.optString("app") != "LinesFollow") { toast("That isn't a Lines Follow backup"); return }
            AlertDialog.Builder(this)
                .setTitle("Restore this backup?")
                .setMessage("It replaces the script, edits, marks, notes, progress and settings on this phone.")
                .setPositiveButton("Restore") { _, _ ->
                    val e = prefs.edit()
                    o.optJSONObject("settings")?.let { st -> for (k in st.keys()) when (val v = st.get(k)) {
                        is Boolean -> e.putBoolean(k, v); is Int -> e.putInt(k, v); is Long -> e.putLong(k, v)
                        is Double -> e.putFloat(k, v.toFloat()); is String -> e.putString(k, v) } }
                    val lib = o.optJSONArray("library")
                    if (lib != null && lib.length() > 0) {
                        val a = JSONArray()
                        for (i in 0 until lib.length()) {
                            val one = lib.getJSONObject(i); val id = one.optString("id")
                            a.put(JSONObject().put("id", id).put("title", one.optString("title")))
                            one.optJSONObject("script")?.let { e.putString("script@$id", it.toString()) }
                            e.putInt("pos@$id", one.optInt("pos", 0))
                            e.putString("runs@$id", one.optJSONArray("runs")?.toString() ?: "[]")
                            e.putString("timing@$id", one.optJSONObject("timing")?.toString() ?: "{}")
                        }
                        e.putString("library", a.toString())
                        cur = o.optString("current", a.getJSONObject(0).optString("id"))
                        e.putString("current", cur)
                    } else {
                        // an older backup with one script: it replaces the open one
                        o.optJSONArray("runs")?.let { e.putString(k("runs"), it.toString()) }
                        o.optJSONObject("script")?.let { e.putString(k("script"), it.toString()) }
                        e.putInt(k("pos"), o.optInt("pos", 0))
                    }
                    e.apply()
                    runs = try { JSONArray(prefs.getString(k("runs"), "[]")) } catch (_: Exception) { JSONArray() }
                    timing = try { JSONObject(prefs.getString(k("timing"), "{}") ?: "{}") } catch (_: Exception) { JSONObject() }
                    fontScale = prefs.getFloat("fontScale", 1f); applyFont()
                    showLevel = prefs.getInt("show", 0); updateShowBtn()
                    readOn = prefs.getBoolean("readOn", false)
                    showNotes = prefs.getBoolean("showNotes", true)
                    locked = prefs.getBoolean("locked", false); applyLock()
                    loadSavedScript()
                    restartListening()
                    toast("Restored")
                }
                .setNegativeButton("Cancel", null)
                .show()
        } catch (e: Exception) {
            toast("Couldn't read that backup")
        }
    }

    // ---------------- show less of the script ----------------
    private val SHOW_NAMES = arrayOf("Whole script", "3 lines", "1 line", "A few words", "1 word")

    private fun updateShowBtn() {
        showBtn.text = "Show: " + SHOW_NAMES[showLevel].lowercase()
        showBtn.contentDescription = "Show: " + SHOW_NAMES[showLevel] + ". Tap to change how much of your script is shown"
    }

    private fun chooseShow() {
        AlertDialog.Builder(this)
            .setTitle("How much of your script to show")
            .setSingleChoiceItems(SHOW_NAMES, showLevel) { d, which -> setShow(which); d.dismiss() }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun setShow(level: Int) {
        showLevel = level.coerceIn(0, 4)
        prefs.edit().putInt("show", showLevel).apply()
        updateShowBtn()
        setPos(p, smooth = false, force = false)
        scheduleState()
    }

    /** Hides your upcoming words past the chosen amount. Cues and headings stay; hidden words keep their space. */
    private fun applyHiding(sp: Spannable, now: DispWord?) {
        for (h in hideSpans) sp.removeSpan(h)
        hideSpans.clear()
        val fm = model ?: return
        if (showLevel == 0 || now == null) return
        val nowIdx = words.indexOf(now)
        if (nowIdx < 0) return
        var endIdx = nowIdx
        when (showLevel) {
            1, 2 -> {
                var k = fm.units.indexOfFirst { it.sceneIdx == now.si && it.itemIdx == now.ii }
                if (k < 0) return
                var more = if (showLevel == 1) 2 else 0
                while (more > 0 && k + 1 < fm.units.size) { k++; if (fm.units[k].start < fm.units[k].end) more-- }
                val last = fm.units[k].disp.lastOrNull()
                if (last != null) endIdx = max(nowIdx, words.indexOf(last))
            }
            3 -> { var c = 0; var i = nowIdx; while (i < words.size && c < 4) { if (!words[i].skipped) { c++; endIdx = i }; i++ } }
            else -> endIdx = nowIdx
        }
        var i = endIdx + 1
        while (i < words.size) {
            val a = words[i]
            var j = i
            while (j + 1 < words.size && words[j + 1].si == a.si && words[j + 1].ii == a.ii) j++
            val span = ForegroundColorSpan(PANEL)
            sp.setSpan(span, a.charStart, words[j].charEnd, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
            hideSpans.add(span)
            i = j + 1
        }
    }

    // ---------------- progress over time ----------------

    private fun sceneKey(si: Int): String {
        val sc = script?.scenes?.getOrNull(si) ?: return "?"
        return (sc.id + " " + sc.title).trim()
    }

    private fun currentRun(forceNew: Boolean = false): JSONObject {
        val now = System.currentTimeMillis()
        val last = if (runs.length() > 0) runs.optJSONObject(runs.length() - 1) else null
        // Runs only change when you start a new one; the very first is made for you.
        if (!forceNew && last != null) return last
        val r = JSONObject(); r.put("start", now); r.put("end", now); r.put("scenes", JSONObject())
        runs.put(r)
        while (runs.length() > 60) runs.remove(0)
        return r
    }

    /** Notes that you rehearsed this scene in the current run, adding any looks. */
    private fun noteRehearsed(si: Int, looks: Int) {
        if (script == null) return
        val r = currentRun()
        val sc = r.optJSONObject("scenes") ?: JSONObject().also { r.put("scenes", it) }
        val k = sceneKey(si)
        sc.put(k, sc.optInt(k, 0) + looks)
        r.put("end", System.currentTimeMillis())
        val now = System.currentTimeMillis()
        if (looks > 0 || now - runsSavedAt > 10000) { prefs.edit().putString(k("runs"), runs.toString()).apply(); runsSavedAt = now; scheduleBackup() }
    }

    private fun startNewRun() {
        firedFeeds.clear()
        currentRun(forceNew = true)
        prefs.edit().putString(k("runs"), runs.toString()).apply()
        toast("New run started. Looks from now on count towards this run.")
    }

    private fun showProgress() {
        val sc = script ?: return
        val box = LinearLayout(this)
        box.orientation = LinearLayout.VERTICAL
        box.setPadding(dp(16), dp(8), dp(16), dp(8))
        fun label(s: String, size: Float, color: Int = TEXT, bold: Boolean = false): TextView {
            val t = TextView(this); t.text = s; t.setTextSize(TypedValue.COMPLEX_UNIT_SP, size); t.setTextColor(color)
            if (bold) t.setTypeface(null, Typeface.BOLD); box.addView(t); return t
        }
        val recent = ArrayList<JSONObject>()
        for (i in max(0, runs.length() - 8) until runs.length()) runs.optJSONObject(i)?.let { r -> if ((r.optJSONObject("scenes")?.length() ?: 0) > 0) recent.add(r) }
        label("Each square is a run, oldest on the left, newest on the right. Start a new run from the Menu before each rehearsal. The number is how many times you looked. Green: none. Amber: 1 or 2. Red: 3 or more. Blank: not rehearsed in that run.", 13f, MUTED)
        if (recent.isEmpty()) label("\nNo runs yet. Start following and tap \"I looked\" whenever you need the script.", 15f)
        val fmt = java.text.SimpleDateFormat("d MMM HH:mm", java.util.Locale.UK)
        fun cell(row: LinearLayout, n: Int?, run: JSONObject) {
            val t = TextView(this)
            t.gravity = Gravity.CENTER
            t.setTextSize(TypedValue.COMPLEX_UNIT_SP, 14f)
            t.setTextColor(Color.parseColor("#1B1608"))
            val bg = GradientDrawable(); bg.cornerRadius = dp(6).toFloat()
            when {
                n == null -> { bg.setColor(Color.TRANSPARENT); bg.setStroke(dp(1), Color.parseColor("#3A3548")); t.text = "" }
                n == 0 -> { bg.setColor(OK); t.text = "0" }
                n <= 2 -> { bg.setColor(Color.parseColor("#FFB86B")); t.text = "$n" }
                else -> { bg.setColor(LOOKED); t.text = "$n" }
            }
            t.background = bg
            val when_ = fmt.format(java.util.Date(run.optLong("start")))
            t.contentDescription = if (n == null) "$when_: not rehearsed" else "$when_: looked $n times"
            row.addView(t, LinearLayout.LayoutParams(dp(34), dp(34)).also { it.marginEnd = dp(4) })
        }
        if (recent.isNotEmpty()) {
            label("\nAll scenes", 15f, TEXT, true)
            val totals = LinearLayout(this); totals.orientation = LinearLayout.HORIZONTAL
            for (r in recent) { val m = r.optJSONObject("scenes")!!; var t = 0; for (k in m.keys()) t += m.optInt(k); cell(totals, t, r) }
            box.addView(totals)
            label("Latest run: " + fmt.format(java.util.Date(recent.last().optLong("start"))), 12f, MUTED)
            label("Run times, oldest first: " + recent.joinToString(", ") { clock(it.optInt("secs", 0)) }, 12f, MUTED)
            for (si in sc.scenes.indices) {
                val k = sceneKey(si)
                if (recent.none { it.optJSONObject("scenes")?.has(k) == true }) continue
                label("\n" + k, 14f, TEXT, true)
                val row = LinearLayout(this); row.orientation = LinearLayout.HORIZONTAL
                val seen = ArrayList<Int>()
                for (r in recent) { val m = r.optJSONObject("scenes")!!; val n = if (m.has(k)) m.optInt(k) else null; if (n != null) seen.add(n); cell(row, n, r) }
                box.addView(row)
                val times = recent.mapNotNull { r -> r.optJSONObject("sceneSecs")?.let { st -> if (st.has(k)) st.optInt(k) else null } }.filter { it > 0 }
                if (times.isNotEmpty()) label("Time: " + clock(times.last()) + (if (times.size >= 2) " last run (first: ${clock(times.first())})" else ""), 12f, MUTED)
                if (seen.size >= 2) label(if (seen.last() < seen.first()) "Getting there: ${seen.first()} looks at first, ${seen.last()} last time"
                    else if (seen.last() == 0 && seen.first() == 0) "Solid every time" else "${seen.first()} looks at first, ${seen.last()} last time", 12f, MUTED)
            }
        }
        val sv = ScrollView(this); sv.addView(box)
        AlertDialog.Builder(this)
            .setTitle("My progress")
            .setView(sv)
            .setPositiveButton("Close", null)
            .setNeutralButton("Start a new run") { _, _ -> startNewRun() }
            .setNegativeButton("Clear history") { _, _ ->
                AlertDialog.Builder(this).setTitle("Clear all your progress history?")
                    .setMessage("The red marks on lines stay. This only clears the runs.")
                    .setPositiveButton("Clear") { _, _ -> runs = JSONArray(); prefs.edit().putString(k("runs"), "[]").apply() }
                    .setNegativeButton("Cancel", null).show()
            }
            .show()
    }

    // ---------------- lines you looked at ----------------
    /** Marks the line you're on now: the one you needed to look at. */
    private fun markLooked() {
        val fm = model ?: return
        val u = fm.unitAt(minOf(p, fm.E.size - 1)) ?: return
        val item = script?.scenes?.getOrNull(u.sceneIdx)?.items?.getOrNull(u.itemIdx) ?: return
        setLooked(u.sceneIdx, u.itemIdx, item.looked + 1)
        noteRehearsed(u.sceneIdx, 1)
        Toast.makeText(this, "Marked \"${shorten(item.t).take(40)}\"" + (if (item.looked > 1) " (${item.looked} times)" else ""), Toast.LENGTH_SHORT).show()
    }

    /** Changes only the marks: no need to rebuild the following or restart the microphone. */
    private fun setLooked(si: Int, ii: Int, n: Int) {
        val item = script?.scenes?.getOrNull(si)?.items?.getOrNull(ii) ?: return
        item.looked = max(0, n)
        item.lookedAt = if (n > 0) System.currentTimeMillis() else 0L
        redrawKeepingPlace()
    }

    private fun redrawKeepingPlace(save: Boolean = true) {
        val fm = model ?: return
        val y = scroll.scrollY
        val keep = p
        render(fm)
        p = -1
        setPos(keep, smooth = false, force = false)
        text.post { scroll.scrollTo(0, y) }
        if (save) saveScript()
        broadcastScript()
    }

    private fun showLooked() {
        val sc = script ?: return
        val list = ArrayList<Triple<Int, Int, Item>>()
        sc.scenes.forEachIndexed { si, s -> s.items.forEachIndexed { ii, it -> if (it.cue == null && it.looked > 0) list.add(Triple(si, ii, it)) } }
        if (list.isEmpty()) { toast("No marks yet. Tap \"I looked\" whenever you need to look at the script."); return }
        list.sortWith(compareByDescending<Triple<Int, Int, Item>> { it.third.looked }.thenBy { it.first }.thenBy { it.second })
        val labels = list.map { (si, _, it) -> "${it.looked}x  ${sc.scenes[si].id}  ${shorten(it.t)}" }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("Lines I've looked at (${list.size})")
            .setItems(labels) { _, which ->
                val (si, ii, _) = list[which]
                model?.let { m -> tail.clear(); setPos(m.posFor(si, ii, 0), force = true) }
            }
            .setNeutralButton("Clear all marks") { _, _ ->
                AlertDialog.Builder(this).setTitle("Clear all the marks?")
                    .setPositiveButton("Clear") { _, _ ->
                        for (s in sc.scenes) for (it in s.items) { it.looked = 0; it.lookedAt = 0 }
                        redrawKeepingPlace()
                    }.setNegativeButton("Cancel", null).show()
            }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun confirmUndoAll() {
        if (script == null) return
        AlertDialog.Builder(this)
            .setTitle("Undo all skips and changes?")
            .setMessage("Every skipped word, line and scene comes back, and all wording goes back to the original.")
            .setPositiveButton("Undo all") { _, _ -> edit("undoAll", -1, -1, -1, true, null) }
            .setNegativeButton("Cancel", null)
            .show()
    }

    /** One place for every change to the script, from this screen or from a remote page. */
    private fun edit(op: String, si: Int, ii: Int, wi: Int, value: Boolean, newText: String?) {
        if (locked) { toast("The script is locked for performance"); return }
        val sc = script ?: return
        val fm = model ?: return
        val keep = fm.refFor(p)
        val scene = sc.scenes.getOrNull(si)
        val item = if (ii >= 0) scene?.items?.getOrNull(ii) else null
        when (op) {
            "skipWord" -> { item ?: return; if (value) item.skipWords.add(wi) else item.skipWords.remove(wi) }
            "skipItem" -> { item ?: return; item.skip = value }
            "skipScene" -> { scene ?: return; scene.skip = value }
            "readAloud" -> { item ?: return; if (item.cue != null) return; item.readAloud = value }
            "text" -> {
                item ?: return; val t = newText?.trim() ?: return
                if (t.isEmpty()) return
                if (item.orig == null) item.orig = item.t
                item.t = t; item.skipWords.clear()
                if (item.orig == t) item.orig = null
            }
            "restore" -> { item ?: return; val o = item.orig ?: return; item.t = o; item.orig = null; item.skipWords.clear() }
            "undoAll" -> for (s in sc.scenes) {
                s.skip = false
                for (it in s.items) { it.skip = false; it.skipWords.clear(); it.orig?.let { o -> it.t = o }; it.orig = null }
            }
            else -> return
        }
        val y = scroll.scrollY
        val nm = FollowModel(sc)
        model = nm
        render(nm)
        setupScenes(nm)
        p = -1
        val np = if (keep != null) nm.posFor(keep.first, keep.second, keep.third) else nm.E.size
        setPos(np, smooth = false, force = false)
        text.post { scroll.scrollTo(0, y) }
        saveScript()
        broadcastScript()
        restartListening()   // the vocabulary may have changed
    }

    // ---------------- sharing ----------------
    private fun saveNewCredentials() {
        online.newCredentials()
        prefs.edit().putString("room", online.room).putString("key", online.keyB64Url).apply()
    }

    private val stateTask = Runnable { sendState() }
    private fun scheduleState(delay: Long = 120) {
        handler.removeCallbacks(stateTask)
        handler.postDelayed(stateTask, delay)
    }

    private fun stateJson(): String {
        val o = JSONObject()
        o.put("type", "state")
        val fm = model
        val r = fm?.refFor(p)
        o.put("now", if (r == null) JSONObject.NULL else JSONArray(listOf(r.first, r.second, r.third)))
        viewRef()?.let { o.put("view", JSONArray(it.toList())) }
        o.put("paused", paused)
        o.put("font", fontScale.toDouble())
        o.put("show", showLevel)
        o.put("readOn", readOn)
        o.put("locked", locked)
        o.put("showNotes", showNotes)
        o.put("status", statusText)
        o.put("live", statusLive)
        o.put("title", titleView.text.toString())
        return o.toString()
    }

    private fun scriptJson(): String {
        val o = JSONObject()
        o.put("type", "script")
        val sc = script
        o.put("script", if (sc == null) JSONObject.NULL else JSONObject(sc.toJson()))
        return o.toString()
    }

    private fun sharing() = local.running || online.wanted
    private fun broadcast(json: String) {
        if (local.running) local.send(json)
        if (online.wanted) online.send(json)
    }
    private fun sendState() { if (sharing()) broadcast(stateJson()) }
    private fun broadcastScript() { if (sharing()) { broadcast(scriptJson()); scheduleState() } }

    override fun onRemoteJoined() {
        runOnUiThread { broadcast(scriptJson()); broadcast(stateJson()) }
    }

    override fun onRemoteStatus() {
        runOnUiThread {
            if (online.connected) prefs.edit().putInt("relayRoute", online.route).apply()
            refreshShare?.invoke()
        }
    }

    override fun onRemoteMessage(json: String) {
        runOnUiThread {
            try {
                val o = JSONObject(json)
                val fm = model
                fun ref(k: String): IntArray? = o.optJSONArray(k)?.let { a -> IntArray(a.length()) { a.optInt(it) } }
                when (o.optString("type")) {
                    "hello" -> onRemoteJoined()
                    "jump" -> { val r = ref("ref") ?: return@runOnUiThread; fm ?: return@runOnUiThread
                        tail.clear(); cancelReading(false)
                        val si = r[0]; val ii = r.getOrElse(1) { 0 }
                        val it = script?.scenes?.getOrNull(si)?.items?.getOrNull(ii)
                        if (it?.cue != null) tapCue(si, ii)
                        else { val np = fm.posFor(si, ii, r.getOrElse(2) { 0 }); lastArrival = np; setPos(np, force = true) } }
                    "step" -> stepLine(if (o.optInt("dir") < 0) -1 else 1)
                    "pause" -> setPaused(o.optBoolean("value", !paused))
                    "font" -> changeFont(o.optDouble("delta", 0.0).toFloat())
                    "scroll" -> { val r = ref("ref") ?: return@runOnUiThread
                        charFor(r[0], r.getOrElse(1) { -1 }, r.getOrElse(2) { -1 })?.let { scrollToChar(it, true) } }
                    "looked" -> markLooked()
                    "feed" -> feedNow(manual = true)
                    "feedPoint" -> setFeed(o.optInt("si", -1), o.optInt("ii", -1), o.optInt("wi", -1),
                        if (o.optBoolean("remove", false)) null else Feed(o.optString("t", "").ifBlank { null }, o.optBoolean("always", false)))
                    "feedZone" -> setFeedZone(o.optInt("si", -1), o.optInt("ii", -1), o.optBoolean("value", true))
                    "mark" -> setMark(o.optInt("si", -1), o.optInt("ii", -1), o.optInt("wi", -1), o.optString("kind"))
                    "note" -> setNote(o.optInt("si", -1), o.optInt("ii", -1), o.optString("t"))
                    "show" -> setShow(o.optInt("level", 0))
                    "read" -> setReadOn(o.optBoolean("value", !readOn))
                    "unlook" -> setLooked(o.optInt("si", -1), o.optInt("ii", -1), 0)
                    "edit" -> edit(o.optString("op"), o.optInt("si", -1), o.optInt("ii", -1), o.optInt("wi", -1),
                        o.optBoolean("value", true), if (o.has("t")) o.optString("t") else null)
                }
            } catch (_: Exception) {}
        }
    }

    private fun showShare() {
        val box = LinearLayout(this)
        box.orientation = LinearLayout.VERTICAL
        box.setPadding(dp(20), dp(8), dp(20), dp(8))
        fun label(s: String, size: Float = 15f, bold: Boolean = false, color: Int = TEXT): TextView {
            val t = TextView(this); t.text = s; t.setTextColor(color); t.setTextSize(TypedValue.COMPLEX_UNIT_SP, size)
            if (bold) t.setTypeface(null, Typeface.BOLD)
            t.setPadding(0, dp(6), 0, dp(4)); box.addView(t); return t
        }
        fun row(vararg bs: Button) {
            val r = LinearLayout(this); r.orientation = LinearLayout.HORIZONTAL; r.setPadding(0, dp(4), 0, dp(4))
            bs.forEachIndexed { i, b -> r.addView(b, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).also { if (i < bs.size - 1) it.marginEnd = dp(6) }) }
            box.addView(r)
        }
        label("Anyone with a link can see your screen and move, scroll and edit the script while that link is turned on.", 13f, color = MUTED)

        label("Same Wi-Fi or your hotspot", 16f, true)
        label("Works without internet. They need to be on the same Wi-Fi as this phone, or connected to its hotspot.", 13f, color = MUTED)
        val localStatus = label("", 14f)
        val localToggle = button("") {
            if (local.running) local.stop() else local.start()
            prefs.edit().putBoolean("shareLocal", local.running).apply()
            handler.postDelayed({ refreshShare?.invoke() }, 300)
        }
        val localSend = button("Send link") {
            val ip = LocalServer.localAddresses().firstOrNull()
            if (ip == null) toast("This phone isn't on Wi-Fi or a hotspot") else sendLink("http://$ip:${local.port}/")
        }
        row(localToggle, localSend)

        label("Anywhere online", 16f, true)
        label("Needs internet on both ends. It goes through a free public relay, but everything is scrambled with a key that's only in your link.", 13f, color = MUTED)
        val onlineStatus = label("", 14f)
        val onlineToggle = button("") {
            if (online.wanted) online.stop() else online.start()
            prefs.edit().putBoolean("shareOnline", online.wanted).apply()
            refreshShare?.invoke()
        }
        val onlineSend = button("Send link") {
            if (online.wanted && !online.connected) toast("Not connected yet. The link may change once it connects.")
            prefs.edit().putString("sentLink", online.link()).apply()
            sendLink(online.link())
            refreshShare?.invoke()
        }
        row(onlineToggle, onlineSend)
        row(button("Make a new link (the old one stops working)") {
            val was = online.wanted
            online.stop(); saveNewCredentials()
            if (was) handler.postDelayed({ online.start(); refreshShare?.invoke() }, 800)
            toast("New online link made. Send it again to anyone who should have it.")
            refreshShare?.invoke()
        })

        refreshShare = {
            val ips = LocalServer.localAddresses()
            localToggle.text = if (local.running) "Turn off" else "Turn on"
            localStatus.text = when {
                !local.running -> "Off"
                ips.isEmpty() -> "On, but this phone isn't on Wi-Fi or a hotspot"
                else -> "On at http://${ips.first()}:${local.port}/" + (if (local.viewers > 0) "\n${local.viewers} connected" else "")
            }
            onlineToggle.text = if (online.wanted) "Turn off" else "Turn on"
            val sent = prefs.getString("sentLink", null)
            onlineStatus.text = when {
                !online.wanted -> "Off"
                online.connected -> "On and connected through ${online.relayName()}" +
                    if (sent != null && sent != online.link()) "\nThe link has changed since you last sent it. Send it again." else ""
                else -> "Connecting through ${online.relayName()}..." +
                    if (online.lastError.isNotEmpty()) "\nLast problem: ${online.lastError}" else ""
            }
        }
        refreshShare?.invoke()
        val sv = ScrollView(this); sv.addView(box)
        shareDialog = AlertDialog.Builder(this)
            .setTitle("Share my screen")
            .setView(sv)
            .setPositiveButton("Done", null)
            .setOnDismissListener { refreshShare = null }
            .show()
    }

    private fun sendLink(link: String) {
        val i = Intent(Intent.ACTION_SEND)
        i.type = "text/plain"
        i.putExtra(Intent.EXTRA_TEXT, link)
        try { startActivity(Intent.createChooser(i, "Send the link")) } catch (e: Exception) { toast(link) }
    }

    // ---------------- speech (Vosk, fully offline) ----------------
    // ---------------- the speech model: downloaded once, kept across app updates ----------------
    /** A speech model downloaded once and kept on the phone. */
    private class ModelSpec(val dir: String, val label: String, val fallback: String? = null) {
        val urls: List<String> get() = listOf("https://github.com/personal-project-maker/lines/releases/download/speech-model/$dir.zip") + listOfNotNull(fallback)
    }
    private val VOSK = ModelSpec("vosk-model-en-us-0.22-lgraph", "built-in speech model", "https://alphacephei.com/vosk/models/vosk-model-en-us-0.22-lgraph.zip")
    private val KROKO = ModelSpec("sherpa-onnx-streaming-zipformer-en-kroko-2025-08-06", "strong offline speech model")
    private val NEMO = ModelSpec("sherpa-onnx-nemotron-speech-streaming-en-0.6b-int8-2026-01-14", "strongest offline speech model")

    private fun modelDir(m: ModelSpec) = if (m === VOSK) File(filesDir, "vosk-en-us-0.22-lgraph") else File(filesDir, m.dir)
    private fun modelReady(m: ModelSpec) = File(modelDir(m), ".complete").exists()
    private fun specFor(e: String): ModelSpec? = when (e) { "vosk" -> VOSK; "kroko" -> KROKO; "nemo" -> NEMO; else -> null }

    private fun loadSpeechModel() {
        val spec = specFor(engine) ?: return            // Google's recogniser needs no download
        if (!modelReady(spec)) { offerModelDownload(spec); return }
        if (loadingModel) return
        loadingModel = true
        setStatus("Getting the speech model ready...", false)
        thread {
            try {
                if (spec === VOSK) {
                    File(filesDir, "model").let { old -> if (old.exists()) old.deleteRecursively() } // the old small model
                    val m = Model(modelDir(spec).absolutePath)
                    runOnUiThread { loadingModel = false; voskModel = m; if (model != null) setStatus("Ready", false); startListening() }
                } else {
                    val r = buildSherpa(spec)
                    runOnUiThread { loadingModel = false; sherpa?.release(); sherpa = r; sherpaFor = spec.dir; if (model != null) setStatus("Ready", false); startListening() }
                }
            } catch (e: Throwable) {
                runOnUiThread { loadingModel = false; setStatus("Couldn't load the speech model: ${e.message}", false); note("Model load failed: ${e.message}") }
            }
        }
    }

    private fun offerModelDownload(spec: ModelSpec) {
        if (modelAsked) return
        modelAsked = true
        val cm = getSystemService(CONNECTIVITY_SERVICE) as ConnectivityManager
        if (cm.isActiveNetworkMetered) {
            AlertDialog.Builder(this)
                .setTitle("Download the ${spec.label}?")
                .setMessage("Lines Follow needs to download the ${spec.label} once (it's large). You're on mobile data. Download now, or wait for Wi-Fi?")
                .setPositiveButton("Download now") { _, _ -> downloadModel(spec) }
                .setNegativeButton("Wait for Wi-Fi") { _, _ -> modelAsked = false; setStatus("Speech model not downloaded yet. It will ask again when you reopen the app.", false) }
                .setCancelable(false)
                .show()
        } else downloadModel(spec)
    }

    private fun downloadModel(spec: ModelSpec) {
        setStatus("Downloading the ${spec.label} (one time only)...", false)
        thread {
            var lastErr = ""
            for (url in spec.urls) {
                try {
                    val tmp = File(cacheDir, "model.zip")
                    var conn = java.net.URL(url).openConnection() as java.net.HttpURLConnection
                    conn.instanceFollowRedirects = true
                    conn.connectTimeout = 20000; conn.readTimeout = 30000
                    // follow redirects by hand too (some hosts change domain)
                    var hops = 0
                    while (conn.responseCode in 300..399 && hops < 5) {
                        val loc = conn.getHeaderField("Location") ?: break
                        conn.disconnect(); conn = java.net.URL(loc).openConnection() as java.net.HttpURLConnection
                        conn.connectTimeout = 20000; conn.readTimeout = 30000; hops++
                    }
                    if (conn.responseCode != 200) throw Exception("server said ${conn.responseCode}")
                    val total = conn.contentLengthLong
                    var got = 0L; var lastPct = -1
                    conn.inputStream.use { input -> FileOutputStream(tmp).use { out ->
                        val buf = ByteArray(65536)
                        while (true) {
                            val n = input.read(buf); if (n < 0) break
                            out.write(buf, 0, n); got += n
                            if (total > 0) { val pct = (got * 100 / total).toInt(); if (pct != lastPct) { lastPct = pct
                                runOnUiThread { setStatus("Downloading the ${spec.label} (one time only): $pct%", false) } } }
                        }
                    } }
                    runOnUiThread { setStatus("Unpacking the speech model...", false) }
                    val dest = modelDir(spec); val work = File(dest.path + ".part")
                    work.deleteRecursively(); work.mkdirs()
                    java.util.zip.ZipInputStream(java.io.BufferedInputStream(java.io.FileInputStream(tmp))).use { z ->
                        while (true) {
                            val e = z.nextEntry ?: break
                            // drop the zip's top folder
                            val rel = e.name.substringAfter('/', "")
                            if (rel.isEmpty() || rel.contains("..")) continue
                            val f = File(work, rel)
                            if (e.isDirectory) f.mkdirs() else { f.parentFile?.mkdirs(); FileOutputStream(f).use { z.copyTo(it) } }
                        }
                    }
                    tmp.delete()
                    dest.deleteRecursively()
                    if (!work.renameTo(dest)) throw Exception("couldn't save the model")
                    File(dest, ".complete").writeText("ok")
                    runOnUiThread { modelAsked = false; loadSpeechModel() }
                    return@thread
                } catch (e: Throwable) {
                    lastErr = e.message ?: e.javaClass.simpleName
                }
            }
            runOnUiThread {
                modelAsked = false
                setStatus("Couldn't download the speech model ($lastErr). Check the internet and reopen the app.", false)
            }
        }
    }

    // ---------------- learning your voice ----------------
    /** Counts of (script word, heard word); two or more means it's accepted from then on. */
    private var learnedCounts = JSONObject()

    private fun loadLearned() {
        learnedCounts = try { JSONObject(prefs.getString("learned", "{}") ?: "{}") } catch (_: Exception) { JSONObject() }
        Words.learned.clear()
        for (e in learnedCounts.keys()) { val hs = learnedCounts.optJSONObject(e) ?: continue
            for (h in hs.keys()) if (hs.optInt(h) >= 2) Words.learned.getOrPut(e) { HashSet() }.add(h) }
    }

    private fun learn(pairs: List<Pair<String, String>>) {
        if (pairs.isEmpty()) return
        for ((e, h) in pairs) {
            val hs = learnedCounts.optJSONObject(e) ?: JSONObject().also { learnedCounts.put(e, it) }
            val n = hs.optInt(h, 0) + (if (training) 2 else 1)
            hs.put(h, n)
            if (n >= 2) Words.learned.getOrPut(e) { HashSet() }.add(h)
        }
        prefs.edit().putString("learned", learnedCounts.toString()).apply()
    }

    private fun forgetLearned() {
        val n = Words.learned.values.sumOf { it.size }
        AlertDialog.Builder(this)
            .setTitle("Forget what it's learned?")
            .setMessage(if (n == 0) "It hasn't learned anything yet." else "It has learned $n words the recogniser tends to hear differently in your voice. Forgetting them starts again from scratch.")
            .setPositiveButton("Forget") { _, _ -> learnedCounts = JSONObject(); Words.learned.clear(); prefs.edit().remove("learned").apply(); toast("Forgotten") }
            .setNegativeButton("Keep", null)
            .show()
    }

    // ---------------- which recogniser ----------------
    private fun chooseEngine() {
        val keys = arrayOf("android", "kroko", "nemo", "vosk")
        val names = arrayOf(
            "Google: online when there's internet, on the phone when not (recommended)",
            "Strong offline: keeps up, no internet needed (one-time download)",
            "Strongest offline: most accurate offline, bigger download, uses more battery",
            "Basic built-in (the first one)")
        AlertDialog.Builder(this)
            .setTitle("Speech recogniser")
            .setSingleChoiceItems(names, keys.indexOf(engine).coerceAtLeast(0)) { d, which ->
                d.dismiss()
                engine = keys[which]
                prefs.edit().putString("engine", engine).apply()
                note("Recogniser set to $engine")
                stopListening()
                val spec = specFor(engine)
                if (spec == null || (spec === VOSK && voskModel != null) || (spec !== VOSK && sherpaFor == spec.dir && sherpa != null)) startListening()
                else { modelAsked = false; loadSpeechModel() }
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    /**
     * What you're saying doesn't match where it thinks you are: look through the whole script.
     * Returns true if it found you somewhere else and moved there.
     */
    private fun findAgain(fm: FollowModel, h: List<String>, final: Boolean): Boolean {
        if (final) { lostBuf.addAll(h); while (lostBuf.size > 16) lostBuf.removeAt(0) }
        val probe = (if (final) lostBuf else lostBuf + h).takeLast(12)
        val now = System.currentTimeMillis()
        if (probe.size < 4 || (!final && now - lastGlobalTry < 500)) return false
        lastGlobalTry = now
        // someone else's line (live or recorded): you're at the start of your next line after it
        if (followOthers) fm.locateCueWord(probe, p)?.let { ci ->
            // it's another actor speaking: that's not losing you
            lostBuf.clear(); endGuess(); lastMissAt = 0L
            val target = fm.cueNext[ci]
            val left = fm.cueWordsLeft(ci)
            // show where they are in their lines
            charFor(fm.cueSi[ci], fm.cueIi[ci], -1)?.let { scrollToChar(it, true) }
            if (left <= 3) cueDoneFor = target
            // you'd finished your line but it hadn't caught up: you're now waiting through their part
            val behind = p < target && (fm.unitAt(minOf(p, fm.E.size - 1))?.let { p > it.start } ?: false)
            if (target != p && (left <= 3 || behind)) {
                // their part is ending (or you'd already finished your line): your next line is up
                tail.clear(); uttStart = -1
                note("Heard another actor (${left} words left in their part): word $p -> $target")
                lastArrival = target
                setPos(target, smooth = true, force = left <= 3)
            }
            lastHeardMoveAt = now
            return true
        }
        val np = fm.locateAhead(probe, p) ?: (if (probe.size >= 6) fm.locateAnywhere(probe, p) else null) ?: return false
        if (kotlin.math.abs(np - p) <= 2) return false
        endGuess()
        lostBuf.clear()
        tail.clear()
        uttStart = -1
        cancelReading(false)
        grammarCenter = -100000
        note("Lost, found again: word $p -> $np")
        lastHeardMoveAt = now
        lastArrival = np            // you're already speaking: don't read the cues you skipped
        setPos(np, smooth = false, force = true)
        return true
    }

    // ---------------- auto-scroll while lost, at your own pace ----------------
    private fun lineKey(u: LineUnit) = "${u.sceneIdx}.${u.itemIdx}"

    /** Your usual milliseconds per word: for this line if known, else your overall pace. */
    private fun msPerWord(u: LineUnit?): Double {
        val v = if (u != null && timing.optDouble(lineKey(u), -1.0) > 0) timing.optDouble(lineKey(u)) else timing.optDouble("_all", 450.0)
        return max(330.0, v)
    }

    /** When a line finishes by recognition, remember how long it took per word. */
    private fun noteLineTiming() {
        val fm = model ?: return
        val now = System.currentTimeMillis()
        val u = fm.unitAt(minOf(p, fm.E.size - 1))
        // finished the previous line?
        if (lineEnterKey.isNotEmpty() && (u == null || lineKey(u) != lineEnterKey)) {
            val prev = fm.units.firstOrNull { lineKey(it) == lineEnterKey }
            if (prev != null && guessFrom < 0 && !training) {
                val words = prev.end - prev.start
                val per = (now - lineEnterAt).toDouble() / max(1, words)
                if (words >= 3 && per in 150.0..1500.0) {
                    val old = timing.optDouble(lineEnterKey, -1.0)
                    timing.put(lineEnterKey, if (old > 0) old * 0.6 + per * 0.4 else per)
                    val all = timing.optDouble("_all", -1.0)
                    timing.put("_all", if (all > 0) all * 0.8 + per * 0.2 else per)
                    prefs.edit().putString(k("timing"), timing.toString()).apply()
                }
            }
            lineEnterKey = ""
        }
        if (u != null && lineEnterKey.isEmpty() && p > u.start) { lineEnterKey = lineKey(u); lineEnterAt = now }
    }

    /** Called often: if you're talking but it can't place you, keep moving at your pace through this line. */
    private fun guessTick(now: Long) {
        val fm = model ?: return
        if (paused || speech == null || readingBlock != 0 || training || !prefs.getBoolean("autoScroll", true)) { endGuess(); return }
        val talking = now - lastVoiceAt < 1200
        if (!talking) return
        // start only when it's heard you say things that don't match, not just a gap between bursts of words
        if (guessFrom < 0 && (now - lastHeardMoveAt < 2500 || now - lastMissAt > 1500)) return
        val u = fm.unitAt(minOf(p, fm.E.size - 1)) ?: return
        if (p >= u.end) return
        if (guessFrom < 0 && p == u.start) {
            // at the start of your line with another actor's part before it: wait for them
            val cueWords = fm.cueWordsBefore(p)
            if (cueWords > 0 && cueDoneFor != p && !readOn) {
                val waited = if (arrivedPos == p) now - arrivedAt else 0L
                if (waited < cueWords * 420L + 1500L) return
            }
        }
        if (guessFrom < 0) { guessFrom = p; guessAcc = 0.0; note("Lost you; auto-scrolling from word $p") }
        guessAcc += 250.0 / msPerWord(u)
        if (guessAcc >= 1.0) {
            val step = guessAcc.toInt(); guessAcc -= step
            val np = minOf(u.end, p + step)
            if (np != p) { setPos(np); markGuess() }
        }
    }

    private fun endGuess() {
        if (guessFrom < 0) return
        guessFrom = -1
        (text.text as? Spannable)?.let { it.removeSpan(guessSpan); it.removeSpan(guessItalic) }
    }

    /** Shows the words it moved past without hearing as "guessed". */
    private fun markGuess() {
        val sp = text.text as? Spannable ?: return
        if (guessFrom < 0) return
        val a = words.firstOrNull { it.from >= guessFrom && it.from < it.to } ?: return
        val b = words.lastOrNull { it.to <= p && it.from < it.to } ?: return
        if (b.charEnd <= a.charStart) return
        sp.setSpan(guessSpan, a.charStart, b.charEnd, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
        sp.setSpan(guessItalic, a.charStart, b.charEnd, Spannable.SPAN_EXCLUSIVE_EXCLUSIVE)
    }

    /** Green: locked on. Amber: guessing or looking for you. Grey: not listening. */
    private fun updateLight(now: Long) {
        if (speech == null || !statusLive) return
        val unsure = guessFrom >= 0 || lostBuf.size >= 3 || (now - lastVoiceAt < 1500 && now - lastHeardMoveAt > 4000)
        (dot.background as GradientDrawable).setColor(if (unsure) Color.parseColor("#FFB86B") else OK)
        dot.contentDescription = if (unsure) "Not sure where you are" else "Following you"
    }

    // ---------------- training read-through ----------------
    private fun toggleTraining() {
        training = !training
        note("Training ${if (training) "on" else "off"}")
        if (training) AlertDialog.Builder(this)
            .setTitle("Training read-through")
            .setMessage("Read the script through calmly, at your normal pace. It learns how the recogniser hears your voice from every phrase, instead of waiting for mistakes to repeat. Feeds, looks and run times are paused while training. Turn it off from the Menu when you've finished.")
            .setPositiveButton("Start", null)
            .show()
        else toast("Training finished. It learned ${Words.learned.values.sumOf { it.size }} words.")
        setStatus(if (training) "Training: read through calmly" else statusText, statusLive)
    }

    private fun setFollowOthers(on: Boolean) {
        followOthers = on
        prefs.edit().putBoolean("followOthers", on).apply()
        grammarCenter = -100000; maybeUpdateGrammar()
        toast(if (on) "Following other characters' lines too" else "Following only your lines")
    }

    /** Keeps the recogniser listening for the stretch of script around you. */
    private fun maybeUpdateGrammar() {
        val fm = model ?: return
        if (kotlin.math.abs(p - grammarCenter) < 120) return
        grammarCenter = p
        (speech as? AndroidLoop)?.bias = fm.linesAhead(p)
        val m = speech as? MicLoop ?: return
        val vm = voskModel ?: return
        val g = fm.windowGrammar(p, cues = followOthers)
        thread {
            val r = try { Recognizer(vm, 16000f, g) } catch (_: Throwable) { null } ?: return@thread
            m.offer(r)
        }
    }

    private fun hasMic(): Boolean =
        Build.VERSION.SDK_INT < 23 || checkSelfPermission(Manifest.permission.RECORD_AUDIO) == PackageManager.PERMISSION_GRANTED

    /**
     * Reads the microphone in tenth-of-a-second chunks and feeds the recogniser,
     * so your place updates about twice as often as with Vosk's own helper.
     */
    interface Mic { fun stop() }

    /**
     * Reads the microphone in tenth-of-a-second chunks and feeds the recogniser.
     * A new phrase list arrives as a ready-built recogniser and is swapped in at a pause,
     * so building it never interrupts listening.
     */
    inner class MicLoop(first: Recognizer) : Mic {
        @Volatile private var running = true
        @Volatile private var rec: Recognizer = first
        @Volatile private var pending: Recognizer? = null
        private var thread: Thread? = null
        val alive: Boolean get() = running

        /** Hands over a recogniser built for a new stretch of script; replaces any not yet used. */
        @Synchronized fun offer(r: Recognizer) {
            if (!running) { try { r.close() } catch (_: Throwable) {}; return }
            pending?.let { old -> try { old.close() } catch (_: Throwable) {} }
            pending = r
        }

        @Synchronized private fun takePending(): Recognizer? { val r = pending; pending = null; return r }

        @SuppressLint("MissingPermission")
        fun start(): Boolean {
            val rate = 16000
            val min = AudioRecord.getMinBufferSize(rate, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT)
            // about 4 seconds in reserve, so a hiccup doesn't lose words
            val ar = AudioRecord(MediaRecorder.AudioSource.VOICE_RECOGNITION, rate, AudioFormat.CHANNEL_IN_MONO,
                AudioFormat.ENCODING_PCM_16BIT, max(min, rate * 2 * 4))
            if (ar.state != AudioRecord.STATE_INITIALIZED) { ar.release(); return false }
            val dev = chosenInput()
            routeBluetooth(dev)
            dev?.let { d -> try { ar.setPreferredDevice(d) } catch (_: Exception) {} }
            var ns: NoiseSuppressor? = null; var agc: AutomaticGainControl? = null
            if (prefs.getBoolean("nr", true)) {
                try { if (NoiseSuppressor.isAvailable()) ns = NoiseSuppressor.create(ar.audioSessionId)?.also { it.enabled = true } } catch (_: Exception) {}
                try { if (AutomaticGainControl.isAvailable()) agc = AutomaticGainControl.create(ar.audioSessionId)?.also { it.enabled = true } } catch (_: Exception) {}
            }
            ar.startRecording()
            val used = try { ar.routedDevice?.let { "${it.type}:${it.productName}" } } catch (_: Exception) { null }
            note("Microphone started: ${used ?: "unknown"}, noise reduction ${ns != null}")
            thread = Thread {
                val buf = ShortArray(rate / 10)
                try {
                    while (running) {
                        val n = ar.read(buf, 0, buf.size)
                        if (n < 0) throw IllegalStateException("the microphone stopped working (error $n)")
                        if (n == 0) continue
                        val r = rec
                        val done = r.acceptWaveForm(buf, n)
                        val res = if (done) r.result else r.partialResult
                        if (done) takePending()?.let { next -> rec = next; try { r.close() } catch (_: Throwable) {} }
                        handler.post { if (running) { if (done) onResult(res) else onPartialResult(res) } }
                    }
                } catch (e: Exception) {
                    handler.post { if (running) onError(e) }
                } finally {
                    try { ar.stop() } catch (_: Exception) {}
                    try { ns?.release() } catch (_: Exception) {}
                    try { agc?.release() } catch (_: Exception) {}
                    ar.release()
                    try { rec.close() } catch (_: Throwable) {}
                    takePending()?.let { try { it.close() } catch (_: Throwable) {} }
                }
            }
            thread?.start()
            return true
        }

        override fun stop() {
            running = false
            try { thread?.join(800) } catch (_: Exception) {}
        }
    }

    private var sherpa: com.k2fsa.sherpa.onnx.OnlineRecognizer? = null
    private var sherpaFor = ""
    @Volatile private var loadingModel = false

    private fun buildSherpa(spec: ModelSpec): com.k2fsa.sherpa.onnx.OnlineRecognizer {
        val d = modelDir(spec).absolutePath
        val kroko = spec === KROKO
        val tr = if (kroko) com.k2fsa.sherpa.onnx.OnlineTransducerModelConfig(encoder = "$d/encoder.onnx", decoder = "$d/decoder.onnx", joiner = "$d/joiner.onnx")
            else com.k2fsa.sherpa.onnx.OnlineTransducerModelConfig(encoder = "$d/encoder.int8.onnx", decoder = "$d/decoder.int8.onnx", joiner = "$d/joiner.int8.onnx")
        val mc = com.k2fsa.sherpa.onnx.OnlineModelConfig(transducer = tr, tokens = "$d/tokens.txt", numThreads = if (kroko) 2 else 4,
            modelType = if (kroko) "zipformer2" else "")
        val cfg = com.k2fsa.sherpa.onnx.OnlineRecognizerConfig(
            featConfig = com.k2fsa.sherpa.onnx.FeatureConfig(sampleRate = 16000, featureDim = 80),
            modelConfig = mc,
            // a phrase ends after about 0.8 seconds of quiet once you've spoken
            endpointConfig = com.k2fsa.sherpa.onnx.EndpointConfig(
                rule1 = com.k2fsa.sherpa.onnx.EndpointRule(false, 2.0f, 0.0f),
                rule2 = com.k2fsa.sherpa.onnx.EndpointRule(true, 0.8f, 0.0f),
                rule3 = com.k2fsa.sherpa.onnx.EndpointRule(false, 0.0f, 15.0f)),
            enableEndpoint = true,
            decodingMethod = "greedy_search")
        return com.k2fsa.sherpa.onnx.OnlineRecognizer(null, cfg)
    }

    /** The stronger offline recogniser: streams words as you speak. */
    inner class SherpaLoop(private val rec: com.k2fsa.sherpa.onnx.OnlineRecognizer) : Mic {
        @Volatile private var running = true
        private var thread: Thread? = null

        @SuppressLint("MissingPermission")
        fun start(): Boolean {
            val rate = 16000
            val min = AudioRecord.getMinBufferSize(rate, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT)
            val ar = AudioRecord(MediaRecorder.AudioSource.VOICE_RECOGNITION, rate, AudioFormat.CHANNEL_IN_MONO,
                AudioFormat.ENCODING_PCM_16BIT, max(min, rate * 2 * 4))
            if (ar.state != AudioRecord.STATE_INITIALIZED) { ar.release(); return false }
            val dev = chosenInput()
            routeBluetooth(dev)
            dev?.let { d -> try { ar.setPreferredDevice(d) } catch (_: Exception) {} }
            var ns: NoiseSuppressor? = null; var agc: AutomaticGainControl? = null
            if (prefs.getBoolean("nr", true)) {
                try { if (NoiseSuppressor.isAvailable()) ns = NoiseSuppressor.create(ar.audioSessionId)?.also { it.enabled = true } } catch (_: Exception) {}
                try { if (AutomaticGainControl.isAvailable()) agc = AutomaticGainControl.create(ar.audioSessionId)?.also { it.enabled = true } } catch (_: Exception) {}
            }
            ar.startRecording()
            note("Microphone started (strong recogniser): ${try { ar.routedDevice?.let { "${it.type}:${it.productName}" } } catch (_: Exception) { null }}")
            thread = Thread {
                val buf = ShortArray(rate / 10)
                val f = FloatArray(buf.size)
                val stream = rec.createStream()
                var last = ""
                try {
                    while (running) {
                        val n = ar.read(buf, 0, buf.size)
                        if (n < 0) throw IllegalStateException("the microphone stopped working (error $n)")
                        if (n == 0) continue
                        for (i in 0 until n) f[i] = buf[i] / 32768f
                        stream.acceptWaveform(if (n == f.size) f else f.copyOf(n), rate)
                        while (rec.isReady(stream)) rec.decode(stream)
                        val t = rec.getResult(stream).text.trim().lowercase()
                        if (t != last) { last = t; val js = JSONObject().put("partial", t).toString(); handler.post { if (running) onPartialResult(js) } }
                        if (rec.isEndpoint(stream)) {
                            if (t.isNotEmpty()) { val js = JSONObject().put("text", t).toString(); handler.post { if (running) onResult(js) } }
                            rec.reset(stream); last = ""
                        }
                    }
                } catch (e: Exception) {
                    handler.post { if (running) onError(e) }
                } finally {
                    try { ar.stop() } catch (_: Exception) {}
                    try { ns?.release() } catch (_: Exception) {}
                    try { agc?.release() } catch (_: Exception) {}
                    ar.release()
                    try { stream.release() } catch (_: Throwable) {}
                }
            }
            thread?.start()
            return true
        }

        override fun stop() {
            running = false
            try { thread?.join(800) } catch (_: Exception) {}
        }
    }

    /** Android's own recogniser, restarted after each phrase so it keeps listening. */
    inner class AndroidLoop : Mic {
        private var sr: SpeechRecognizer? = null
        private var srOnline: SpeechRecognizer? = null
        private var offlineUntil = 0L          // after a network problem, stay offline for a while
        var usingOnline = false
        @Volatile private var running = true
        var bias: ArrayList<String> = ArrayList()

        fun start(): Boolean {
            if (Build.VERSION.SDK_INT >= 31 && SpeechRecognizer.isOnDeviceRecognitionAvailable(this@MainActivity))
                sr = SpeechRecognizer.createOnDeviceSpeechRecognizer(this@MainActivity)
            if (prefs.getBoolean("onlineOk", true) && SpeechRecognizer.isRecognitionAvailable(this@MainActivity)) {
                val google = android.content.ComponentName("com.google.android.googlequicksearchbox", "com.google.android.voicesearch.serviceapi.GoogleRecognitionService")
                srOnline = try {
                    packageManager.getPackageInfo(google.packageName, 0)
                    SpeechRecognizer.createSpeechRecognizer(this@MainActivity, google)
                } catch (_: Exception) { SpeechRecognizer.createSpeechRecognizer(this@MainActivity) }
            }
            if (sr == null && srOnline == null) return false
            sr?.setRecognitionListener(listener())
            srOnline?.setRecognitionListener(listener())
            listen()
            return true
        }

        private fun online(): Boolean {
            if (srOnline == null || System.currentTimeMillis() < offlineUntil) return false
            if (sr == null) return true
            return try {
                val cm = getSystemService(CONNECTIVITY_SERVICE) as ConnectivityManager
                val caps = cm.getNetworkCapabilities(cm.activeNetwork)
                caps != null && caps.hasCapability(android.net.NetworkCapabilities.NET_CAPABILITY_VALIDATED)
            } catch (_: Exception) { false }
        }

        private fun listener() = object : android.speech.RecognitionListener {
                override fun onReadyForSpeech(params: Bundle?) {}
                override fun onBeginningOfSpeech() {}
                override fun onRmsChanged(rmsdB: Float) {}
                override fun onBufferReceived(buffer: ByteArray?) {}
                override fun onEndOfSpeech() {}
                override fun onEvent(eventType: Int, params: Bundle?) {}
                override fun onPartialResults(partialResults: Bundle?) {
                    val t = partialResults?.getStringArrayList(SpeechRecognizer.RESULTS_RECOGNITION)?.firstOrNull() ?: return
                    if (running) onPartialResult(JSONObject().put("partial", t).toString())
                }
                override fun onResults(results: Bundle?) {
                    val t = results?.getStringArrayList(SpeechRecognizer.RESULTS_RECOGNITION)?.firstOrNull() ?: ""
                    if (running) { onResult(JSONObject().put("text", t).toString()); listen() }
                }
                override fun onError(error: Int) {
                    if (!running) return
                    if (usingOnline && error in intArrayOf(SpeechRecognizer.ERROR_NETWORK, SpeechRecognizer.ERROR_NETWORK_TIMEOUT, SpeechRecognizer.ERROR_SERVER)) {
                        if (sr != null) { offlineUntil = System.currentTimeMillis() + 30000; note("Google online failed ($error); using offline for 30 seconds") }
                        listen(); return
                    }
                    when (error) {
                        SpeechRecognizer.ERROR_NO_MATCH, SpeechRecognizer.ERROR_SPEECH_TIMEOUT -> listen()
                        SpeechRecognizer.ERROR_LANGUAGE_NOT_SUPPORTED, SpeechRecognizer.ERROR_LANGUAGE_UNAVAILABLE -> {
                            setStatus("Android's recogniser needs offline English. In Settings, search for \"offline speech recognition\" and download English (UK).", false)
                            handler.postDelayed({ listen() }, 10000)
                        }
                        SpeechRecognizer.ERROR_INSUFFICIENT_PERMISSIONS -> setStatus("Microphone permission is needed", false)
                        else -> handler.postDelayed({ listen() }, if (error == SpeechRecognizer.ERROR_RECOGNIZER_BUSY) 300L else 800L)
                    }
                }
            }

        private fun listen() {
            if (!running) return
            val i = Intent(RecognizerIntent.ACTION_RECOGNIZE_SPEECH)
            i.putExtra(RecognizerIntent.EXTRA_LANGUAGE_MODEL, RecognizerIntent.LANGUAGE_MODEL_FREE_FORM)
            i.putExtra(RecognizerIntent.EXTRA_LANGUAGE, "en-GB")
            i.putExtra(RecognizerIntent.EXTRA_PARTIAL_RESULTS, true)
            val on = online()
            if (on != usingOnline) { usingOnline = on; note("Google recogniser now ${if (on) "online" else "offline"}") }
            i.putExtra(RecognizerIntent.EXTRA_PREFER_OFFLINE, !on)
            i.putExtra(RecognizerIntent.EXTRA_SPEECH_INPUT_COMPLETE_SILENCE_LENGTH_MILLIS, 1500L)
            if (Build.VERSION.SDK_INT >= 33 && bias.isNotEmpty()) i.putStringArrayListExtra(RecognizerIntent.EXTRA_BIASING_STRINGS, bias)
            try { (if (on) srOnline else sr)?.startListening(i) } catch (_: Exception) { handler.postDelayed({ listen() }, 800) }
        }

        override fun stop() {
            running = false
            for (r in listOf(sr, srOnline)) { try { r?.cancel() } catch (_: Exception) {}; try { r?.destroy() } catch (_: Exception) {} }
            sr = null; srOnline = null
        }
    }

    private fun startListening() {
        val fm = model ?: return
        if (paused || !visible || speech != null || readingBlock != 0) return
        if (!hasMic()) {
            requestPermissions(arrayOf(Manifest.permission.RECORD_AUDIO), REQ_MIC)
            return
        }
        grammarCenter = p
        uttStart = -1
        if (engine == "kroko" || engine == "nemo") {
            val spec = specFor(engine)!!
            val r = sherpa
            if (r == null || sherpaFor != spec.dir) { loadSpeechModel(); return }
            val l = SherpaLoop(r)
            if (!l.start()) { setStatus("Couldn't start the microphone", false); return }
            speech = l
            lastPartial = ""
            setStatus("Listening (${if (engine == "nemo") "strongest" else "strong"} offline recogniser). It moves when you speak.", true)
            return
        }
        if (engine == "android") {
            val a = AndroidLoop()
            a.bias = fm.linesAhead(p)
            if (a.start()) {
                speech = a
                lastPartial = ""
                setStatus("Listening (Android's recogniser). It moves when you speak.", true)
                return
            }
            engine = "vosk"
            toast("Android's own recogniser isn't available, so using the built-in one")
        }
        val vm = voskModel ?: run { if (engine == "vosk") loadSpeechModel(); return }
        if (starting) return
        starting = true
        val grammar = fm.windowGrammar(p, cues = followOthers)
        setStatus("Starting to listen...", false)
        thread {
            val rec = try { Recognizer(vm, 16000f, grammar) } catch (e: Exception) { null }
            runOnUiThread {
                starting = false
                if (rec == null) { setStatus("Couldn't start the recogniser", false); return@runOnUiThread }
                if (paused || !visible || speech != null || readingBlock != 0 || model == null) { rec.close(); return@runOnUiThread }
                val m = MicLoop(rec)
                if (!m.start()) { rec.close(); setStatus("Couldn't start the microphone", false); return@runOnUiThread }
                speech = m
                lastPartial = ""
                setStatus("Listening. It moves when you speak.", true)
            }
        }
    }

    private fun stopListening() {
        try { speech?.stop() } catch (_: Exception) {}   // the loop closes its own recognisers
        unrouteBluetooth()
        speech = null
        recognizer = null
    }

    private fun restartListening() {
        val was = speech != null
        stopListening()
        if (was || (!paused && visible)) startListening()
    }

    private fun setPaused(v: Boolean) {
        paused = v
        pauseBtn.text = if (paused) "Resume" else "Pause"
        if (paused) {
            cancelReading(false)
            stopListening()
            setStatus("Paused", false)
        } else {
            tail.clear()
            startListening()
        }
        scheduleState()
    }

    override fun onRequestPermissionsResult(requestCode: Int, permissions: Array<out String>, grantResults: IntArray) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults)
        if (requestCode != REQ_MIC) return
        if (grantResults.isNotEmpty() && grantResults[0] == PackageManager.PERMISSION_GRANTED) startListening()
        else setStatus("Microphone permission is needed to follow you. You can still use the buttons.", false)
    }

    override fun onPartialResult(hypothesis: String?) {
        val t = try { JSONObject(hypothesis ?: return).optString("partial") } catch (e: Exception) { return }
        if (t == lastPartial) return
        lastPartial = t
        if (realWords(t)) { lastVoiceAt = System.currentTimeMillis(); showHeard(t) }
        heard(t, final = false)
    }

    override fun onResult(hypothesis: String?) {
        val t = try { JSONObject(hypothesis ?: return).optString("text") } catch (e: Exception) { return }
        lastPartial = ""
        if (realWords(t)) lastVoiceAt = System.currentTimeMillis()
        heard(t, final = true)
    }

    override fun onFinalResult(hypothesis: String?) {
        onResult(hypothesis)
    }

    override fun onError(exception: Exception?) {
        note("Microphone error: ${exception?.message}")
        setStatus("Microphone problem, retrying: ${exception?.message ?: "unknown"}", false)
        stopListening()
        handler.postDelayed({ startListening() }, 1500)
    }

    override fun onTimeout() {
        stopListening()
        startListening()
    }

    // ---------------- lifecycle ----------------
    override fun onStart() {
        super.onStart()
        visible = true
        startListening()
    }

    override fun onStop() {
        super.onStop()
        prefs.edit().putString(k("runs"), runs.toString()).apply()
        if (prefs.getString("backupUri", null) != null) { handler.removeCallbacks(backupTask); backupNow(pickIfNeeded = false) }
        cancelReading(false)
        visible = false
        stopListening()
        if (!paused && model != null) setStatus("Ready", false)
    }

    override fun onDestroy() {
        super.onDestroy()
        try { tts?.shutdown() } catch (_: Exception) {}
        stopListening()
        local.stop()
        online.stop()
        try { voskModel?.close() } catch (_: Exception) {}
        try { sherpa?.release() } catch (_: Throwable) {}
    }

    private fun toast(msg: String) = Toast.makeText(this, msg, Toast.LENGTH_LONG).show()
}
