import OMAStatements.S_oeis_a238597

/-!
The finite range needs one witness up to 195 and two after that. A single
certified prime-count table supplies the ranks of all finite witnesses.
For larger inputs the residue of the multiplier modulo three restricts the
eligible prime classes. The prime 2 is never a witness.
-/

namespace OMA.R_oeis_a238597_R1

open OMA.S_oeis_a238597

private def term (n p : ℕ) : ℕ := p * (2 * n - 1) - 2

private def gcdTest (b blocker n : ℕ) : Bool :=
  decide (b < n ∧ n < (b + 1)^2 ∧ n.gcd blocker = 1)

private theorem gcdTest_spec {b blocker n : ℕ} (hb : 1 ≤ b)
    (hdiv : ∀ d : ℕ, 1 ≤ d → d ≤ b → d ∣ blocker) (hfac : blocker ∣ b.factorial)
    (hlo : b < n) (hhi : n < (b + 1)^2) : gcdTest b blocker n = true ↔ n.Prime := by
  constructor
  · intro hh
    have hcop := (of_decide_eq_true hh : b < n ∧ n < (b + 1)^2 ∧ n.gcd blocker = 1).2.2
    by_contra hn
    have hmin := Nat.minFac_prime (by omega : n ≠ 1)
    have hle := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hb' : n.minFac ≤ b := by
      by_contra! h
      nlinarith only [hle, hhi, Nat.pow_le_pow_left (show b + 1 ≤ n.minFac by omega) 2]
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hdiv _ hmin.pos hb')
    rw [hcop] at hd
    exact hmin.not_dvd_one hd
  · intro hn
    exact decide_eq_true ⟨hlo, hhi, (hn.coprime_factorial_of_lt hlo).coprime_dvd_right hfac⟩

private def blocker64 : ℕ := 1182266884102822267511361600

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem blocker64_checked :
    ((List.range 64).all fun j => decide ((j + 1) ∣ blocker64)) = true := by decide

private theorem div_blocker64 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 64) : d ∣ blocker64 := by
  have h := List.all_eq_true.mp blocker64_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem blocker64_dvd : blocker64 ∣ (64 : ℕ).factorial := by decide

private def blocker256 : ℕ := 16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem blocker256_checked :
    ((List.range 256).all fun j => decide ((j + 1) ∣ blocker256)) = true := by decide

private theorem div_blocker256 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 256) : d ∣ blocker256 := by
  have h := List.all_eq_true.mp blocker256_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem blocker256_dvd : blocker256 ∣ (256 : ℕ).factorial := by decide

private def blocker1536 : ℕ := 104374286823136217652449079400688020170171295235660557427266610007269613183695775873507614824259212568117812398440155187892427294342237831644132917368568504346899707721677437489697782415231494278939742137312546491035455565397519793608525067536810825050855114358939055832202900513257171818825714673129445459895267427119765947326069754660502539508744951512929572841531871979821474765391717082372318657422624751151640871763373219994675969937701124617629050961001877581781352314935195119022252547663240104399656955372792554231620137328675825798460900645085227185467351784820294320350053837629584701771317070532293327121751609539038135886840438072539872429782189160320000

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem blocker1536_checked :
    ((List.range 1536).all fun j => decide ((j + 1) ∣ blocker1536)) = true := by decide

private theorem div_blocker1536 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 1536) : d ∣ blocker1536 := by
  have h := List.all_eq_true.mp blocker1536_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem blocker1536_dvd : blocker1536 ∣ (1536 : ℕ).factorial := by decide


private def primeTest (n : ℕ) : Bool :=
  if n ≤ 64 then decide n.Prime
  else if n < 4096 then gcdTest 64 blocker64 n
  else if n < 65536 then gcdTest 256 blocker256 n
  else gcdTest 1536 blocker1536 n

private theorem primeTest_spec {n : ℕ} (hn : n < 2359296) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs
  · exact decide_eq_true_iff
  · exact gcdTest_spec (by decide) div_blocker64 blocker64_dvd (by omega) (by omega)
  · exact gcdTest_spec (by decide) div_blocker256 blocker256_dvd (by omega) (by omega)
  · exact gcdTest_spec (by decide) div_blocker1536 blocker1536_dvd (by omega) (by omega)

private def checkBlock (f : ℕ → Bool) (j : ℕ) : Bool :=
  (List.range 64).all fun i => f (64 * j + i)

private theorem check_at {f : ℕ → Bool} {N : ℕ} (hc : ∀ j < N, checkBlock f j = true)
    {i : ℕ} (hi : i < 64 * N) : f i = true := by
  have h := List.all_eq_true.mp (hc (i / 64) (by omega)) (i % 64)
    (List.mem_range.mpr (by omega))
  have he : 64 * (i / 64) + i % 64 = i := by omega
  rwa [he] at h

private def rankWords : Array ℕ := #[
  946433497803085978749661830768782514246122528816237896806525148886683804540886522634703222475265829616291860709527630140834474779671790796395642083147776,
  1629763417954879105164213976114635248452305727752948786571629495730450424811630135692025935502341875071384623299215461887873613345612178533635052367122962,
  2260719085246295439261815152330896144582630359140690235608485694938522807213634150324232311624591904449232719294030775638310489897751717983967792336936735,
  2839300502811325682536167364935144535331842381395073414081383776491988188430287204618677117997338065393751085279178095304256973627089541871598440574364715,
  3470256166968799135313404258880212348374806574601584953646940786851005854507139608267131118389542915151711698777703486288902757443807125079352787351320374,
  3995847170297642537127180458590267708890900276240799807512525638598087862777060182845231711390191695738853013964700291295407149607333025872757484192678466,
  4521848948921769240129759367793263344606052177327748024159769894016407863360772124993820969345278420368050029761149261532790560647932421951095376223947852,
  5100224974138291332461896370111806834384560438357245030776535727646647796184515505320145630964586317414582969924075089754138960340910635740783381159827286,
  5520862088799845101721283292342290133272779790337422819242608283185664490979004750710852701872663156574229316392933604667538190782693907852908268684927329,
  6046658478209406535102000139529041274296905337537257412094253174863714674406252577555029463492215182904493116234513236319093474221930031791198798831315561,
  6625034503425880806531110347216655137958355799507456679685145959501817937462202950618085872241389094263835136369676085556480127304987997973985070809379955,
  7098251257028433757868324161940356467680194528884880466294033303496433878942764271439018005498533116394214002626680994733566288459369030625175692222824062,
  7624047643303908847949263146683981253365586861495438293352071844597376168923944653647188078120052353388554484275755542470237859411469957007653656309827719,
  8097264396906509620919203962784050442554315389168155045001140561400080006508158999381376950243942315826335298618611037854734567370460455096669676449665425,
  8517901508434120509587926808979102147510045403394866948619827791634695244930423723966434717886032023856377525071522085245836088866232797050210655906994842,
  9043697894709595599668876927724469979429399300185015677173121770685030504867893824277353300359079359426889539111761205413319708806168573160220527725552290,
  9516709259097583281384228680941603558773842146086815567641408027764837634867467749980157315341849230063499444136482948823100611994042765234836352424258732,
  9989926009566145531957429563231221657390760939763992363648227956721764206468507580458676887541519400194359294967418012781985652974425859033509376795456949,
  10410768507174378811116717405533602519230497822036767755247616879569147357774920412679045411498457895850414956931061601119305180545698618343391815926792126,
  14467751988815185862
]

private def rank (i : ℕ) : ℕ := (rankWords[i / 64]! / 256 ^ (i % 64)) % 256

private def checkRank (i : ℕ) : Bool :=
  if i < 1223 then decide (rank (i + 1) = rank i + if primeTest (i + 1) then 1 else 0)
  else true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank0 : checkBlock checkRank 0 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank1 : checkBlock checkRank 1 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank2 : checkBlock checkRank 2 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank3 : checkBlock checkRank 3 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank4 : checkBlock checkRank 4 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank5 : checkBlock checkRank 5 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank6 : checkBlock checkRank 6 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank7 : checkBlock checkRank 7 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank8 : checkBlock checkRank 8 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank9 : checkBlock checkRank 9 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank10 : checkBlock checkRank 10 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank11 : checkBlock checkRank 11 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank12 : checkBlock checkRank 12 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank13 : checkBlock checkRank 13 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank14 : checkBlock checkRank 14 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank15 : checkBlock checkRank 15 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank16 : checkBlock checkRank 16 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank17 : checkBlock checkRank 17 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank18 : checkBlock checkRank 18 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedRank19 : checkBlock checkRank 19 = true := by decide

private theorem checkedRank (j : ℕ) (hj : j < 20) :
    checkBlock checkRank j = true := by
  interval_cases j
  · exact checkedRank0
  · exact checkedRank1
  · exact checkedRank2
  · exact checkedRank3
  · exact checkedRank4
  · exact checkedRank5
  · exact checkedRank6
  · exact checkedRank7
  · exact checkedRank8
  · exact checkedRank9
  · exact checkedRank10
  · exact checkedRank11
  · exact checkedRank12
  · exact checkedRank13
  · exact checkedRank14
  · exact checkedRank15
  · exact checkedRank16
  · exact checkedRank17
  · exact checkedRank18
  · exact checkedRank19

private theorem rank_eq (i : ℕ) (hi : i ≤ 1223) : rank i = Nat.primeCounting i := by
  induction i with
  | zero =>
    have h : rank 0 = 0 := by decide
    rw [h, Nat.primeCounting_eq_zero_iff.mpr (by decide)]
  | succ i ih =>
    have hc := check_at checkedRank (i := i) (by omega : i < 64 * 20)
    rw [checkRank, if_pos (by omega : i < 1223)] at hc
    have hr := of_decide_eq_true hc
    have he : primeTest (i + 1) = true ↔ (i + 1).Prime := primeTest_spec (by omega)
    rw [ih (by omega)] at hr
    change rank (i + 1) = Nat.count Nat.Prime (i + 1 + 1)
    change rank (i + 1) = Nat.count Nat.Prime (i + 1) + _ at hr
    rw [Nat.count_succ]
    by_cases hp : (i + 1).Prime
    · simpa only [he.mpr hp, if_true, if_pos hp] using hr
    · have hf : primeTest (i + 1) = false := Bool.eq_false_iff.mpr (fun h => hp (he.mp h))
      simpa only [hf, Bool.false_eq_true, if_false, if_neg hp] using hr

private def witnessWords : Array ℕ := #[
  5066351861494570765508523994088257022551941429450024828467805099872260611301845815202935811446317743548402070569592688777146775926998513947016695355299688206073161322779019105321837255493739585473873143350832525161120582208008514650972738248141552562706464287088223555242461414550002439037178603233884179550695907150184254770676372313801219559516610624674760080223673223654633795993274083208165351112798267700464844800,
  5066351861495146742847343913264982915366423026133791744289992284226669436915575390992641060728788269228216699705856516792932167921312302589459731433687337316828279184710737084783095123583648496357788597880624631009815403403249596462052813487443279763074270214054558483934978908526090964579148835582014288936730876772748745573215638571050097658675322238274825553012686856228406748157399641578281173838888150209036025859,
  21954210726398671764766048050572701340460466588319517421879254398301408287336752208813633201896286096853765386727945055948890345425503170491003499750215915939742601188382710060243941060002837766546135513488922136830313308688951130589740092527437212317921723216799434607010376183535664870306391063023183264264639988170452396046193697453655252788825975933936430989824121253918592577613560993621090485966688654489141903371,
  245571117995250614471719597962738565824610482078599094566598704645988819062986008352335632440081729621148108357243467600906793499347859589674075002446890150620208898597688491140674468922724304494351160852351298818594235057669990198777060885938057188048994846276696041985318740934883348197749556355166636185095185027644750957456193954699834869123099968702766785411241897831881476552387542165807027871518513738447883859918853,
  252512041476267079766623913527879980643623771847351528776357111850832025050112048603450718950301976740843689252009883112370886249807909084844989234653495684704083172047117788271698089413270383325016449445223475481452658008235055162682133403061162383992942487675471785110373878697642730766480179629153363183273977666473020748777326203772827950001050871962104054243909520726855361210133415418041844910838458468949776740345859,
  17298270111984366715642135092727790011487108085831360050975544026392971819654527467490599547481883839319401878746009468339158777945297873084213818193876483163235834336765713117111306327988052882000299751736760919035030858878508349842377607919646664887201855730350708279481687998959739859349592661222038529720069187592356298566679349547025648474306412745872369691245337190851073170112594957375704406191262484871083695663115,
  17298225583555865473620819929329247364343935710305800675407671496070835106393014474824447457344942455432094016723909529902433463802934884239274381665770261942478108361697426661513255883612625237287319783749622775987787201768631410497148825364271811267277604297086366894464789530599331296162441915818510258559655676238345861252292484827803233056978514586191823426697722686883124203569091469066890829273591480882100426676229,
  107222936691125121174378995456188775554858455106438468285591735690066649393651044367846006831949846626673614721190844690263946354700290924588913470767653016194503236595100449053066733702282620671630931302219542648846912036492891694321935370688484388846427475896466721113795635766293791486347126824479379648548292258663482961038962532057422745879944259443882685483077308533592332273874609344912559532953693397356110394976259,
  38053870322977957198627397477164091285111675681714889160507184595789923831178652536226378587146438301687666588816562365592698068612512263741820353505745794879511837723314178231080506965768179765036240515622705531497756005721233992350730415144248918502357837797636608199662394047753964179501917219972269506333175217277396416098896926229699524645411187967450525787849792014423196874909945029564400899166251894153644800485379,
  390904421502585277279755926108558187278528372714676516137685103111385153073810657706012349129764512133419788601510194665717642271282796987073356620846858843181912158181807396124453984396736625907416563487324436958308676278961782265295833850985405304614861412281648567239275343714961621139409938110234839442537944567471892589040765913058008319577637722299287236876686854268649458959408859616686765990435411291421268741625867,
  148753180088508698005298120156839293664187607535767895601295511674881718431803575813197371303800087354923543044287266350633554338640134913976478689481792269919940267393681845739096803372402510878081065358153387673930029227840064276099107784709417928908372275335021418047456482732244922606317023066627522526388539654455898661021087376041697378471629338391224213117375303894138997846183986567354146054858327105368880562006077,
  44967265181494323307625219843590144529051384607006991732901447546413048076840283252149703713500550781103801537717806836599398083994596437341652574708305011733039827166864905629396348712758341912485843954075111589808057616042011124931860064204488579483133935446699029908227948447666753151922910588901795296283513366374170764622216853118580033187534071594780069193230189792505324100718330969148551134386188794707680568567811,
  79567062579151293097988269535693623894867777886407650843406002875877375463562670524793600940975207892984432007827074457358361103021605344814914747426253386909901305576595166220327576667302564688779215525754342727953188331790059030792091217044597198837418976977976327382727398868749307339770823997999401816226617854842262451117410192823803024198285363548438110979775711115157405101997994044134481842985471781152771199215619,
  833581910843954256039435347560340346173896766891210626217079201718362707901321871665676200187561245727606575710971221096625846426459127453640363433521925269536474315482150071673008589516869833931661522666305559574116073596408951204494173946162046111243385885429941545375017599780454418212158268773714855852976409082023047806551580947154414634843319885859078036982648856860727961762774008361337395417338482987901917981599747,
  44967255286273484425899221959539247908729117604893257267671384132429460727644880888322909923231324295027752773213538319323831057958717865922595778050497862451876064001345062138389543910296496329418713726122700647021497518623981405965745421774199382839584815624547581634292046588257438947473629307051573258657971894411496173026377566745153951047306931730596929202380886660693369872432664197504943953549886617370398728357899,
  17298235482767688320198222094983065500449856310061245549073023652883014715239403536385399836316017278862287275838067472932415578678845744761281770961321089239701074117038428133794890120907820383031508255698732134128535055570261455129501332629330964473046256317430897152913257351320255445517664667863601924968162419830356809351299695827349205500053422675183163200706314385779511701279613602417117377870815593695679329957899,
  88083
]

private def witness (n : ℕ) : ℕ × ℕ :=
  let code := (witnessWords[n / 64]! / 4194304 ^ (n % 64)) % 4194304
  (code % 2048, code / 2048)

private def good (n p : ℕ) : Bool :=
  decide (p ≤ 1223 ∧ p < 2*n ∧ term n p < 2359296) &&
  primeTest p && primeTest (2 * rank p + 1) && primeTest (term n p)

private theorem good_sound {n p : ℕ} (h : good n p = true) : P n p := by
  simp only [good, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hbound, hlt, hz⟩, hp⟩, hr⟩, ht⟩ := h
  have hw : rank p < 256 := Nat.mod_lt _ (by decide)
  have hRank := (primeTest_spec (by omega : 2 * rank p + 1 < 2359296)).mp hr
  rw [rank_eq p hbound] at hRank
  exact ⟨(primeTest_spec (by omega)).mp hp, hlt, hRank, (primeTest_spec hz).mp ht⟩

private def checkWitness (n : ℕ) : Bool :=
  if 2 ≤ n ∧ n ≤ 1024 then
    good n (witness n).1 &&
      (if 195 < n then decide ((witness n).1 < (witness n).2) && good n (witness n).2 else true)
  else true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness0 : checkBlock checkWitness 0 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness1 : checkBlock checkWitness 1 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness2 : checkBlock checkWitness 2 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness3 : checkBlock checkWitness 3 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness4 : checkBlock checkWitness 4 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness5 : checkBlock checkWitness 5 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness6 : checkBlock checkWitness 6 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness7 : checkBlock checkWitness 7 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness8 : checkBlock checkWitness 8 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness9 : checkBlock checkWitness 9 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness10 : checkBlock checkWitness 10 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness11 : checkBlock checkWitness 11 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness12 : checkBlock checkWitness 12 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness13 : checkBlock checkWitness 13 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness14 : checkBlock checkWitness 14 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness15 : checkBlock checkWitness 15 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checkedWitness16 : checkBlock checkWitness 16 = true := by decide

private theorem checkedWitness (j : ℕ) (hj : j < 17) :
    checkBlock checkWitness j = true := by
  interval_cases j
  · exact checkedWitness0
  · exact checkedWitness1
  · exact checkedWitness2
  · exact checkedWitness3
  · exact checkedWitness4
  · exact checkedWitness5
  · exact checkedWitness6
  · exact checkedWitness7
  · exact checkedWitness8
  · exact checkedWitness9
  · exact checkedWitness10
  · exact checkedWitness11
  · exact checkedWitness12
  · exact checkedWitness13
  · exact checkedWitness14
  · exact checkedWitness15
  · exact checkedWitness16

private theorem finite_witness {n : ℕ} (hn : 1 < n) (hb : n ≤ 1024) :
    P n (witness n).1 ∧ (195 < n → (witness n).1 < (witness n).2 ∧ P n (witness n).2) := by
  have h := check_at checkedWitness (i := n) (by omega : n < 64 * 17)
  rw [checkWitness, if_pos ⟨by omega, hb⟩] at h
  obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨good_sound hp, fun hl => ?_⟩
  rw [if_pos hl, Bool.and_eq_true_iff, decide_eq_true_eq] at hrest
  exact ⟨hrest.1, good_sound hrest.2⟩

private theorem finite_P (n : ℕ) : Set.Finite {p | P n p} :=
  (Set.finite_Iio (2*n)).subset fun _ h => h.2.1

private theorem positive {n p : ℕ} (hp : P n p) : 0 < a n :=
  (Set.ncard_pos (finite_P n)).mpr ⟨p, hp⟩

private theorem pair_bound {n p q : ℕ} (hp : P n p) (hq : P n q) (hne : p ≠ q) : 2 ≤ a n := by
  have hs : ({p, q} : Set ℕ) ⊆ {r | P n r} := by
    intro r hr
    rcases Set.mem_insert_iff.mp hr with e | e
    · subst r
      exact hp
    · have h : r = q := Set.mem_singleton_iff.mp e
      subst r
      exact hq
  have h := Set.ncard_le_ncard hs (finite_P n)
  rwa [Set.ncard_pair hne] at h

private def allowed (n p : ℕ) : Prop :=
  p = 3 ∨ n % 3 = 2 ∨ p % 3 + n % 3 = 2

/-- For large inputs every witness exceeds 2 and avoids its forced divisor-three class. -/
theorem witness_residue {n p : ℕ} (hn : 1024 < n) (hp : P n p) : 2 < p ∧ allowed n p := by
  obtain ⟨hp, _, _, ht⟩ := hp
  change (term n p).Prime at ht
  have hp2 : p ≠ 2 := by
    intro e
    subst p
    have hd : 2 ∣ term n 2 := by unfold term; omega
    have hz : term n 2 = 2 := (ht.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp hd
    unfold term at hz
    omega
  refine ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2), ?_⟩
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  by_cases hn2 : n % 3 = 2
  · exact Or.inr (Or.inl hn2)
  refine Or.inr (Or.inr ?_)
  have hp0 : p % 3 ≠ 0 := by
    intro h
    exact hp3 ((hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp (Nat.dvd_of_mod_eq_zero h))
  have hz : 3 < term n p := by
    unfold term
    have hm := Nat.mul_le_mul hp.two_le (show 4 ≤ 2 * n - 1 by omega)
    omega
  have hnd : ¬ 3 ∣ term n p := by
    intro h
    have he := (ht.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp h
    omega
  have hm : (p * (2*n-1)) % 3 ≠ 2 := by
    intro h
    apply hnd
    unfold term
    omega
  rw [Nat.mul_mod] at hm
  have hnmod : (2*n-1)%3 = (2*(n%3)+2)%3 := by omega
  rw [hnmod] at hm
  have hfin : ∀ x y : Fin 3, x.val ≠ 0 → y.val ≠ 2 →
      (x.val * ((2*y.val+2)%3))%3 ≠ 2 → x.val + y.val = 2 := by decide
  exact hfin ⟨p%3, Nat.mod_lt _ (by decide)⟩ ⟨n%3, Nat.mod_lt _ (by decide)⟩ hp0 hn2 hm

private def eligible (p : ℕ) : Prop :=
  2 < p ∧ p.Prime ∧ (2 * Nat.primeCounting p + 1).Prime

/-- When the multiplier is divisible by three, find two eligible prime values. -/
def H1 : Prop := ∀ n : ℕ, 1024 < n → n % 3 = 2 →
  ∃ p q : ℕ, p < q ∧ q < 2*n ∧ eligible p ∧ eligible q ∧ (term n p).Prime ∧ (term n q).Prime

/-- In the other two residue classes only 3 and the allowed nonzero class are needed. -/
def H2 : Prop := ∀ n : ℕ, 1024 < n → n % 3 ≠ 2 →
  ∃ p q : ℕ, p < q ∧ q < 2*n ∧ eligible p ∧ eligible q ∧
    allowed n p ∧ allowed n q ∧ (term n p).Prime ∧ (term n q).Prime

/-- The bounded witnesses and the two residue cases give the exact original bounds. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238597.main := by
  intro h₁ h₂ n hn
  by_cases hb : n ≤ 1024
  · obtain ⟨hp, hq⟩ := finite_witness hn hb
    refine ⟨positive hp, fun hl => ?_⟩
    obtain ⟨hlt, hq⟩ := hq hl
    have hh := pair_bound hp hq hlt.ne
    omega
  have hlarge : ∃ p q : ℕ, p < q ∧ q < 2*n ∧ eligible p ∧ eligible q ∧
      (term n p).Prime ∧ (term n q).Prime := by
    by_cases h : n % 3 = 2
    · exact h₁ n (by omega) h
    obtain ⟨p, q, hpq, hq, hp, hq', _, _, htp, htq⟩ := h₂ n (by omega) h
    exact ⟨p, q, hpq, hq, hp, hq', htp, htq⟩
  obtain ⟨p, q, hpq, hq, hp, hq', htp, htq⟩ := hlarge
  have hlow := pair_bound (show P n p from ⟨hp.2.1, hpq.trans hq, hp.2.2, htp⟩)
    (show P n q from ⟨hq'.2.1, hq, hq'.2.2, htq⟩) hpq.ne
  exact ⟨by omega, fun _ => by omega⟩

end OMA.R_oeis_a238597_R1
