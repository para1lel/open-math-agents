import OMAReductions.R_oeis_a239328_R1

/-!
A witness for each finite input includes a prime multiplier and the ranks
of the primes straddling each endpoint. For the tail, multipliers two and
three are tested first, and every interval containing exactly two primes
already works. Only odd prime counts greater than two remain.
-/

namespace OMA.R_oeis_a239328_R1_H1_R1

open OMA.S_oeis_a239328 (a)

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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem blocker64_checked :
    ((List.range 64).all fun j => decide ((j + 1) ∣ blocker64)) = true := by decide

private theorem div_blocker64 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 64) : d ∣ blocker64 := by
  have h := List.all_eq_true.mp blocker64_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem blocker64_dvd : blocker64 ∣ (64 : ℕ).factorial := by decide

private def blocker256 : ℕ := 16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem blocker256_checked :
    ((List.range 256).all fun j => decide ((j + 1) ∣ blocker256)) = true := by decide

private theorem div_blocker256 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 256) : d ∣ blocker256 := by
  have h := List.all_eq_true.mp blocker256_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem blocker256_dvd : blocker256 ∣ (256 : ℕ).factorial := by decide

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 64 then decide n.Prime
  else if n < 4096 then gcdTest 64 blocker64 n
  else gcdTest 256 blocker256 n

private theorem primeTest_spec {n : ℕ} (hn : n < 65536) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs
  · exact decide_eq_true_iff
  · exact gcdTest_spec (by decide) div_blocker64 blocker64_dvd (by omega) (by omega)
  · exact gcdTest_spec (by decide) div_blocker256 blocker256_dvd (by omega) (by omega)

private def rankWords : Array ℕ := #[
  10028655934656715374044107275649526761596127003041700865064622421746833612676742864907361411226606103605806912942734365415547908847157357541772000701211460251716881537991521909309713279790597073928875405298985729861477901713755727435297415325482519719607635769968082946,
  23185219155551801750304615368167801159685698655219413702911364928944358820948578151369788992359183558535422258050731165124904558287077315045106952030953204623594287794303208111580135511866411188467665131931061223828745937346067106474373284192492052692467879385886572857,
  37502668452752694804158728089892943508017351610621444970109744817952362753840716674012964833270728502208688034893686973985259076063116886510961833736504800888623470030930955936984394478772227009903687623343814618514624362464106417604303682806746417752620306822491226839,
  52207083710769338233456520361938173950850657505139628882695060606682946611328003970531526068868547292644283153033941826415747149902550374194026413268875713479617955458211348700534222864165015160897012134010791711140277165605401025170621666156992061179725955628947424403,
  68652782815800873149688780006563629264016348570498421322905731092968539633880323036685227212602617974586861939137805956323419877237187536124070765497634401233895504623457354031631097101776066043475169011979313793517662626771184879748928312033610737737400625177585698389,
  85678950543521691530576863901057369671148286134131550066225649195970134536137533480927229721690492529308788175259801152822762325625219185858569972856716572486156972185101024701872507492666577201230352657652261942314295681306063032355336082270676861304754141414592759891,
  102124681137601390766940525706077592229084162408911078076054850218928861272940555982710360942472453587236966066649316207417898268311956349057477860355191350094784696708040089609476573348190738635201940220871515523355036545299668623195701180203430820827424195179609442915,
  118376905135388301538111998633991234324192468398846355951428912685824832507084817147572085353803431569479592026230086369952294593335165398025431880340093091782298138369190621559228778042642353614453964096802007019790424338408050047572221245302332180447371129007317404769,
  135790023080001125529776252043068047173765729374378264605279298852586139463832996979067513303892079148212602764105836719162681054805392845818952736774107921944608280829030125022921986170077055086295616927050546020664878692533580558653967138493649645502959855500975885913,
  153203121346271506608842715200917397542099370423592440990546205397917513922239194659893095499678261091063816240267664115355519049406177774624921834505506198910586974764612538168998824139124004362034292893309478677506946146900447219335924999726481078309202422325175046265,
  171196696106952392399515797546598223312330848544027115423977831883908220226780968239693683411981457285384363103755945475227871119776998287473339884329934971746425273791651343148060429683763895121090954822814589915318331224249770321002637534800347646910549001191027364503,
  188609810116425371369494052665657133129895506814525718588874071088840121242257693453272525872091549441504083095999880997513739235612736452194565326569876902946831970469251006057183639925010182612162076221464074585986452009764361899589048201287384671594319034274349929675,
  205700459051172804704935816997697774325728242309631804996032132798096774813774611737171245154548063516984757491698337855038891404887046566110588750960795378490950799963984900298352369460979188853376379516091023468219025445384498935175555252983149944133478654317751195355,
  224790395382821026278191510579533191670481799179505093760509167278520914848455601546638766817161532507585226920613842839518561708584816425306156889204201854965100567785221278733396101095925528399360357928004356252762494427743749107154569160965163731459409666811774327029,
  243815838699139698144306484431675304619228349477645546653027945907931792757026879159457970774038993979551572461140150082002547822848985851618497194810908507800431343940605432194770137076634938040413587427875436118565007468051734993742383828984380415040662344203318188865,
  263163719534113446164725365351839040761020086904020119912049741593275156174200358447376219383500205545431599683863608978907668636109512703048637445664846073600066280761908253582135907382748182668216672317107675016236048218172372158798313637482179765828392461530086923669,
  281544232704584825461928081235623145405423395363706106320438251592725028129794190664984618298791348227806745176174827633467010261784162679740260046329595908662386852208261332008512361272739654040120755250466836052479217461259693260529094656096879657947738515399652335591,
  300247195201293523387434021604895812812841929363623527376762839907411706260411129234128055684507210107348800364191624604167758897839990578569004022519736075236883046432473627931473872254483414277122931415939369238789104555048466728455410951893724561856133368173965173281,
  317853811872880393293677249722038571455973155108911235805162818936178962175804599529466026542097145203437393613537057999564597548593090886612279142010913780088580745266866203895449834581008800062492516764213188593606836523410903152783965790737141560292563419206919054439,
  337266217216075791944484662432204621806453707214369275576207032869535757478065408527031560881925157575478843727442993111498810609870347741029942848617218052142246937779643261394154953099184431704225141646208094543871792558140166121595233148425403071010255955431390439043,
  357517019941362798300214917723529370618785514892666565354450498865105738643002117799544573822678373432318035293256589548334250919805696656288776600032096008206138518023568796909774990498562456297514257028405842690134806390540336888560886359795560187696391085867944077535,
  378283754978580231667421277214619410708850469766539398853210979438172464481007305668372505032140432994218362428130846192739974429561815337869640084794347635217613086100905233495595026041008014835495267276138566938592273541863606664995929496506005534455228853781526113109,
  397373667690979776501346238114176333572677209949049270027393013192437156307216991445966149755105417984127233856122200515687922036347621207899530327426879513022117201223233514642440668853932807197936903099123702657048459050149308010493804648280619547074357179423683276255,
  416205655582000153811186223846721293981195796961621796863856283306977309988078066983127307461388352165567699427235882348958346666510869817962331100837112086478856095315435442876629824102869838553775218189613537042442986153254770598099358731309213119231621112613001097257,
  435295580104144091311638144968445769736771580683385318266435790093426302519540351029012241528388376043389859499588969708814887509192268203813324524030533869912201838687468693854450787022307334647278094902737603125716881461321905398151733301617392279510051609364045591151,
  5107008518749089585190202239460364292135577335325062345,
]

private def rank (i : ℕ) : ℕ := (rankWords[i / 64]! / 16384 ^ (i % 64)) % 16384

private def checkLink (i : ℕ) : Bool :=
  if i < 1612 then
    let p := rank i
    let q := rank (i + 1)
    decide (p < q) && primeTest q &&
      (List.range (q - (p + 1))).all fun d => !(primeTest (p + 1 + d))
  else true

private def checkBlock (f : ℕ → Bool) (j : ℕ) : Bool :=
  (List.range 64).all fun i => f (64*j+i)

private theorem check_at {f : ℕ → Bool} {N : ℕ} (hc : ∀ j < N, checkBlock f j = true)
    {i : ℕ} (hi : i < 64*N) : f i = true := by
  have hh := List.all_eq_true.mp (hc (i / 64) (by omega)) (i % 64)
    (List.mem_range.mpr (by omega))
  have he : 64 * (i / 64) + i % 64 = i := by omega
  rwa [he] at hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks0 : checkBlock checkLink 0 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks1 : checkBlock checkLink 1 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks2 : checkBlock checkLink 2 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks3 : checkBlock checkLink 3 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks4 : checkBlock checkLink 4 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks5 : checkBlock checkLink 5 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks6 : checkBlock checkLink 6 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks7 : checkBlock checkLink 7 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks8 : checkBlock checkLink 8 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks9 : checkBlock checkLink 9 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks10 : checkBlock checkLink 10 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks11 : checkBlock checkLink 11 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks12 : checkBlock checkLink 12 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks13 : checkBlock checkLink 13 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks14 : checkBlock checkLink 14 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks15 : checkBlock checkLink 15 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks16 : checkBlock checkLink 16 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks17 : checkBlock checkLink 17 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks18 : checkBlock checkLink 18 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks19 : checkBlock checkLink 19 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks20 : checkBlock checkLink 20 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks21 : checkBlock checkLink 21 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks22 : checkBlock checkLink 22 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks23 : checkBlock checkLink 23 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks24 : checkBlock checkLink 24 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLinks25 : checkBlock checkLink 25 = true := by decide

private theorem checkedLinks (j : ℕ) (hj : j < 26) : checkBlock checkLink j = true := by
  interval_cases j
  · exact checkedLinks0
  · exact checkedLinks1
  · exact checkedLinks2
  · exact checkedLinks3
  · exact checkedLinks4
  · exact checkedLinks5
  · exact checkedLinks6
  · exact checkedLinks7
  · exact checkedLinks8
  · exact checkedLinks9
  · exact checkedLinks10
  · exact checkedLinks11
  · exact checkedLinks12
  · exact checkedLinks13
  · exact checkedLinks14
  · exact checkedLinks15
  · exact checkedLinks16
  · exact checkedLinks17
  · exact checkedLinks18
  · exact checkedLinks19
  · exact checkedLinks20
  · exact checkedLinks21
  · exact checkedLinks22
  · exact checkedLinks23
  · exact checkedLinks24
  · exact checkedLinks25

private theorem next_rank {i : ℕ} (hi : i < 1612) (hc : checkLink i = true)
    (hp : rank i = Nat.nth Nat.Prime i) : rank (i + 1) = Nat.nth Nat.Prime (i + 1) := by
  simp only [checkLink, if_pos hi, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  obtain ⟨⟨hlt, hq⟩, hgap⟩ := hc
  let p := rank i
  let q := rank (i + 1)
  have hqbound : q < 16384 := Nat.mod_lt _ (by decide)
  have hq' : q.Prime := (primeTest_spec (by omega)).mp hq
  have hgap' : ∀ d < q - (p + 1), ¬(p + 1 + d).Prime := by
    intro d hd hpr
    have hfalse := List.all_eq_true.mp hgap d (List.mem_range.mpr hd)
    have htrue := (primeTest_spec (by omega : p + 1 + d < 65536)).mpr hpr
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  have hcount : Nat.count Nat.Prime q = i + 1 := by
    have hsplit : p + 1 + (q - (p + 1)) = q := by omega
    conv_lhs => rw [← hsplit, Nat.count_add]
    rw [Nat.count_iff_forall_not.mpr hgap', add_zero]
    rw [show p = Nat.nth Nat.Prime i from hp]
    exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime i
  exact ((congrArg (Nat.nth Nat.Prime) hcount).symm.trans (Nat.nth_count hq')).symm

private theorem rank_eq (i : ℕ) (hi : i < 1613) : rank i = Nat.nth Nat.Prime i := by
  induction i with
  | zero => rw [Nat.nth_prime_zero_eq_two]; decide
  | succ i ih => exact next_rank (by omega) (check_at checkedLinks (by omega : i < 64*26)) (ih (by omega))

private theorem count_of_bracket {x i : ℕ} (hi : 0 < i) (hb : i < 1613)
    (hlo : rank (i-1) ≤ x) (hhi : x < rank i) : Nat.primeCounting x = i := by
  rw [rank_eq (i-1) (by omega)] at hlo
  rw [rank_eq i hb] at hhi
  have hl := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr
    (show Nat.nth Nat.Prime (i-1) < x+1 by omega)
  have hu := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr
    (show x+1 ≤ Nat.nth Nat.Prime i by omega)
  change i-1 < Nat.count Nat.Prime (x+1) at hl
  change Nat.count Nat.Prime (x+1) ≤ i at hu
  change Nat.count Nat.Prime (x+1) = i
  omega

private def witnessWords : Array ℕ := #[
  163467575193548860629435104062927743216727746926712174124987270436130572555934785305534371570915109589970432521201900816530433186787961503881287512515414957793589186218295849073290122585596111217980286716621429229802445388869177369426449572455916471584031583042430033874060618688172001820082972179489070347928296392982264675304086077508627210155224277967561629251490799972328834538745176717534333436585425262452949295225163046516287233304525662546642485716192141909114915146496885132692716238455022064334259223712199940698589836457089948581255222584244436992,
  135786796761683035237275558720524233738711454443947850474000402169245849285219598786434890344703031283445340642983906234506581872021976163892074974836907161586236777356218252552342966334094905050597513133015413156676512716897172859396480457986633820725851651159500371553978164264615096616896553944004356828506468782397116359256015696725466382178078406400388337286395458235008889147549381905466041956618721911612601198277594304924691300158068356830461342266760070361468582604598474447608838783730231174542543773503115094936031661629290637684320955546119964930,
  1503997456496713189545382309887983470236304146555475750187646477016780391843884678146702161603866491466346138883877554085510681713438856284311893588128079402107966561462655182446357023491772675653576070401694456149546219649119589265774539663055730897793450100638265131261761321838100531620130773033731064729939950400947293080839089375992667164230379595961729030836880917607683535268480035223223447817284172603535051704900343996866111779803960247469911415044582700695544932447744636939935534696135552969935390008569542252411945924786050074917076829840302673794,
  243911238626185487739096023033667648234731434100660879312224645605938417351247337285910769986057264624693840117149939333760381711592299899050989281947446594365447180900053519197715347849510285442836395686875472469276052759406819432301199781950887497496315052275917451776335302002772417846035912265958894507323078214305854596197362209070893320673475505902769424548221361396041303508123402463968117686769065089587953336663138254200873977033581449475874401954004372620694570224800726761310181253238359177408685719513829609912619485559295075512834699614522451459,
  25434882,
]

private def witness (n : ℕ) : ℕ := (witnessWords[n/64]! / (2^29)^(n%64)) % (2^29)
private def multiplier (n : ℕ) : ℕ := witness n % 128
private def lowerRank (n : ℕ) : ℕ := witness n / 128 % 2048
private def upperRank (n : ℕ) : ℕ := witness n / (128*2048)

private def intervalCount (n p : ℕ) : ℕ :=
  Nat.primeCounting (p*n) - Nat.primeCounting ((p-1)*n)

private def checkWitness (n : ℕ) : Bool :=
  if 3 < n ∧ n ≤ 256 then
    let p := multiplier n
    let l := lowerRank n
    let u := upperRank n
    decide (p < n ∧ 0 < l ∧ l < 1613 ∧ 0 < u ∧ u < 1613 ∧
      rank (l-1) ≤ (p-1)*n ∧ (p-1)*n < rank l ∧ rank (u-1) ≤ p*n ∧ p*n < rank u) &&
      primeTest p && primeTest (u-l)
  else true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem witness0 : checkBlock checkWitness 0 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem witness1 : checkBlock checkWitness 1 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem witness2 : checkBlock checkWitness 2 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem witness3 : checkBlock checkWitness 3 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem witness4 : checkBlock checkWitness 4 = true := by decide

private theorem checkedWitness (j : ℕ) (hj : j < 5) : checkBlock checkWitness j = true := by
  interval_cases j
  · exact witness0
  · exact witness1
  · exact witness2
  · exact witness3
  · exact witness4

private theorem has_term {n p : ℕ} (hpn : p < n) (hp : p.Prime)
    (hc : (intervalCount n p).Prime) : 0 < a n :=
  Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn, hp, hc⟩⟩

private theorem finite_terms {n : ℕ} (hn : 3 < n) (hb : n ≤ 256) : 0 < a n := by
  let p := multiplier n
  let l := lowerRank n
  let u := upperRank n
  have hc := check_at checkedWitness (by omega : n < 64*5)
  rw [checkWitness, if_pos ⟨hn,hb⟩] at hc
  dsimp only at hc
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hpn, hl, hlb, hu, hub, hll, hlt, hul, hut⟩, hp⟩, hpcount⟩ := hc
  have hp' := (primeTest_spec (by omega : p < 65536)).mp hp
  have hpc := (primeTest_spec (by omega : u-l < 65536)).mp hpcount
  have hcl := count_of_bracket hl hlb hll hlt
  have hcu := count_of_bracket hu hub hul hut
  apply has_term hpn hp'
  unfold intervalCount
  rw [hcl, hcu]
  exact hpc

private def residual (n : ℕ) : Prop :=
  ∃ p : ℕ, 5 ≤ p ∧ p < n ∧ p.Prime ∧ 2 < intervalCount n p ∧ (intervalCount n p).Prime

private def noTwo (n : ℕ) : Prop :=
  ∀ p : ℕ, 5 ≤ p → p < n → p.Prime → intervalCount n p ≠ 2

/-- The even tail after eliminating the two small multipliers and counts equal to two. -/
def H1 : Prop := ∀ n : ℕ, 256 < n → n % 2 = 0 → ¬ (intervalCount n 2).Prime →
  ¬ (intervalCount n 3).Prime → noTwo n → residual n

/-- The corresponding odd tail. -/
def H2 : Prop := ∀ n : ℕ, 256 < n → n % 2 = 1 → ¬ (intervalCount n 2).Prime →
  ¬ (intervalCount n 3).Prime → noTwo n → residual n

/-- The finite endpoint certificates and the two restricted tails suffice. -/
theorem main : H1 → H2 → OMA.R_oeis_a239328_R1.H1 := by
  intro h₁ h₂ n hn
  by_cases hb : n ≤ 256
  · exact finite_terms hn hb
  by_cases h2 : (intervalCount n 2).Prime
  · exact has_term (by omega) Nat.prime_two h2
  by_cases h3 : (intervalCount n 3).Prime
  · exact has_term hn Nat.prime_three h3
  by_cases h : noTwo n
  · have hr : residual n := by
      by_cases he : n % 2 = 0
      · exact h₁ n (by omega) he h2 h3 h
      · exact h₂ n (by omega) (by omega) h2 h3 h
    obtain ⟨p, _, hp, hpp, _, hc⟩ := hr
    exact has_term hp hpp hc
  · unfold noTwo at h
    push_neg at h
    obtain ⟨p, _, hp, hpp, hc⟩ := h
    exact has_term hp hpp (hc ▸ Nat.prime_two)

end OMA.R_oeis_a239328_R1_H1_R1
