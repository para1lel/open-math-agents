import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H3_R1

/-
# A gap at 4374 / 2188 when 19 is present and 31 is absent

For @benjorgensen02-glitch's reduction #170399 it suffices to work
without the extra assumption on the Fermat prime. Removing the eight
prescribed primes leaves a target ratio 73359/65536 with relative error
at most 2⁻²⁵⁶. The remaining shifts have three ternary units and may
use 11, 13 and 19 once each, besides the primes still in the support.

Use @adammcarter's path bound. A path starting at r has loss at most
(672 + rate r)/(672*(r+1)). For a successor t with t+1 = 2vr we need
672 + rate t ≤ 2v * rate r. After the ternary budget is spent we have
v ≡ 1 mod 3, so we test v = 1,4 and the next doubling. Shifts above u
consume either a distinct available factor at cost 2/u or a pure power
of two. Bound the latter by a geometric series starting at the next
possible Mersenne exponent. Charge only the excess over 2/u for each
small non-dyadic shift and discard all initial choices whose total
cannot account for the deficit.
-/

open Finset
namespace Gap547

noncomputable section

private def M : ℕ := 10^30
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private def screen (m p : ℕ) : Bool :=
  Nat.ble (Nat.mod (Nat.gcd p m) p) 1

private def refine (p : ℕ) : Bool :=
  cond (Nat.ble 548 p) true (!([17,31,137,547].contains p)) &&
  (cond (Nat.ble 1000000000 p)
    (cond (Nat.ble 100000000000 p)
    (cond (Nat.ble 1000000000000 p)
    (cond (Nat.ble 10000000000000 p)
    (screen 100243685539316270907591763096233454054606591386859508170251423142896414088903094833464383436880531142670870271217662382067955727174170019241128017865672687386226007855195564151081480301631803313272901762842395256299876711013885598450215941237376180681196815327365269561194490044773110220793312498368989827757745364342858236574272089651769305888841579906837906858148893206156194178480918771251918941209081323169983940889520615909357657646309273874486954872023038664839951815179948044369927625176866222696137987362400003156065532407233070050479157631211281653994674784518861274237594221008055035253741361217696752399967000577765156180827112535799773401177146636290170439151129236533148886088506543129002028249178754743266003064858983103367090125086776666163682182616100667765570073736763683724127369293120632999872477100840267838891458551588686975812014200163141331312004827310715660453490291342337176870245050341195903334462950961123523023303616922148670005122383495754006071722436937365640099926850134224269412298406677787188777643282425034799753411541753029514520753682834997664468384615049080707830853393532766582452436981944229226690867665912118084617146570884117030117002860259938453174266657553594493686118414174890035419640203815674254694541832277888065712160876485260430612328882238487253826879425553086959815119765405252476461077747466771935118070984687205958277862297357359632091342340513746481371445498548878503461950422631904183529175578994245010794408302477565684976159772948350033820423938462079740665327332920489639187755417445254413439375513259644875656652892408039465954699687168674380331587519718919943103959695427383771428591845436184908052991172744878250605773905616150651 p &&
     screen 102092690911 p)
    (screen 7774890746026274720499423359687332890967133735321506093591335414844868695588257389654073229473998901572104929036594220860973377670569574465517062494476736147214717944453271076408652810174851174894268155918144682253684441090553090610851371008212095501843063400144082238509988935867041006383088163365820438064389226946584333628043685718856524496777999707837905410811800797534635355891823139503003963120873830063573849915264977329110561900346461275322500620233617593550899009640158749816530699191752161790969649074853820096395341531095796082371103554115274864508206786293191167680378260633793544000228158727862062389016718649118940656998251919750250757541658165748365356355376560430223051017652669999796402137083548160995635179755909777154493091639048452925834764803249993287132905193539550417600493523261868815623510166189529141658247884785016357473426952013941835154453636022450722907939920332763947184252620508579147873946781954084516783746702316825888772311933073460743823527428076397109182323070017932894328751504917156540800007375841848788451599684055140436439119703479414111738052663975804266723703176671202569294770441213561400245691047901233481039924088175509305 p &&
     screen 1418716561 p))
    (screen 1748300776169659667484936264676513213595101020310060247954300279820409026863838472576089272292939303189114350306558783657070199855275245794248041085101546465713304156290079794478769220026538038163411565460742636956186957674804508314971176701075192954948844265215369354268699763937649341780429324858392354021543728602339130587873005148859541406453562190104984693137376403894412676418241967457875870499110870119459053609960678957851207515306787064754586106994666948202240376320669599966021238340322246336799247142238516021943396645130909538260759308840741477997678656840946141110818400450062472306130558916453634399736923963114095292013435783913386659625229547563112131748444823073654860905162426287030827097199510910125095043066629082965394920713825770689070075478371246403227737251965669923880031896667084748783264975343632258900207485015271304073771249179063041247475349593515382521003578221873441019430064697719904426462301999652153838602775896766969886977446446268562043091805549793095182224634454272686561692643135540059785063356604739619908941885924556105728093695559625581596985236149624512049055306223454009711395630371986170739900775082763263057377878419459800040072897121678981936558305 p &&
     screen 74169901 p &&
     screen 59 p))
    (cond (Nat.ble 10000000000 p)
    (screen 203527499061502149820894083389281576330970205937462764958501353878838534187594289423684814370108063310189282693516133486195637565187341616375651060190610426906550578381453228916670734824552182023985639022441881712659529122871394577310898145840848238407562294462233216254925387503490089499875442727854660987138541022079337848126422126185129263466137445813854467216798658440032577939079728227103287852931059546357631399584858045204513763960214852913437901044490727862792951741460015228653713512656842880098926977217869094528541300353986045472656126561517520638991276713278353036701835958411980438134074543066547378442255574373714823495933723020401310836593134951067734082845703542994270186096356527124237852605548208613318125281535020196646791924230995105475444301356679224193081651921926306968087911388929554838129545804583376537755398896927065136486496995699989961857931211866305039430230594837211901141955 p)
    (screen 14982247864307644109050652067992055616012106511904403726419439292068340967479955215547779798140854364919619602146198856218417005869745110034106327519404732848422403699502384215852177107338229363787608977552503131702915968660920680781018088868000675875014456544173701458600102930682442789157036243545969883914548649553664891652835727124968542392191550051965205432956585139237655121750500044620266568768699095759987741399679310680984859716159469430082690405004201881675690873017238562011543966730168212547808913461035705 p)))
    (cond (Nat.ble 10000000 p)
    (cond (Nat.ble 100000000 p)
    (screen 35109009505644187654585374314032717583706660216346527094410652568281746541512030020565584231603197312446186934478098988449968791697394132853260225718048229542102053863510756695647766372383249868147492124038988620621346131967457385420815774116282167354565855 p &&
     screen 556695991 p &&
     screen 23 p)
    (screen 262314011566431920480543697853631412185189110643029658454197957544251622136529592686930319162794341986882165909435 p &&
     screen 11534653 p &&
     screen 89 p))
    (cond (Nat.ble 400000 p)
    (screen 781692322680666655738095 p &&
     screen 1359815135173633697 p &&
     screen 667 p &&
     screen 79 p)
    (screen 4550339858295 p &&
     screen 1255799721620192216483405 p &&
     screen 133594097 p &&
     screen 4323828624811 p))))

private def keep (p : ℕ) : Bool :=
  cond (Nat.ble (Nat.mod (Nat.gcd p 15796600294037956844985091438003776785454710833130209692714649699201264972258586644950260173576675246748640065901213561299849163276439036837866835909333113485215742914915133284613259020962671395492860334236721309940270575538338769703502447851755) p) 1) (refine p) false

-- The numerator of the residual path rate with fixed denominator 672.
private def rate (j p : ℕ) : ℕ :=
  cond (j == 0)
    (cond (keep (2*p-1)) (cond (keep (2*(2*p-1)-1)) 672 420)
      (cond (keep (8*p-1)) (cond (keep (2*(8*p-1)-1)) 168 105) 96))
    (cond (keep (2*p-1)) 672 (cond (keep (4*p-1)) 336 224))

private def fee (j u n : ℕ) : ℕ :=
  (672+rate j (n-1))*M/(672*n)+1 - cond (n == 1 <<< n.log2) 0 (2*M/u)

private def layer (u n : ℕ) (r l : List ℕ) :=
  cond (Nat.ble n u) (cond (keep (Nat.sub n 1)) (n :: r) r) l

-- Once n is the first shift above lo, the cutoff is below 64*n.
-- When the base is coprime to three, only one exponent parity survives.
private def emit (lo u v : ℕ) (l : List ℕ) : List ℕ :=
  forceNat (Nat.shiftLeft v (cond (Nat.ble v lo) (Nat.add (Nat.log2 (Nat.div lo v)) 1) 0)) fun n =>
  forceNat (Nat.mod n 3) fun r => cond (Nat.beq r 0)
    (layer u n (layer u (Nat.mul 2 n) (layer u (Nat.mul 4 n) (layer u (Nat.mul 8 n) (layer u (Nat.mul 16 n) (layer u (Nat.mul 32 n) l l) l) l) l) l) l)
    (cond (Nat.beq r 1)
      (layer u (Nat.mul 2 n) (layer u (Nat.mul 8 n) (layer u (Nat.mul 32 n) l l) l) l)
      (layer u n (layer u (Nat.mul 4 n) (layer u (Nat.mul 16 n) l l) l) l))

private def walk (j lo u : ℕ) : List ℕ → ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun v l => emit lo u v (cond (Nat.beq j 0) l
      (emit lo u (3*v) (cond (Nat.beq j 1) l
        (emit lo u (9*v) (cond (Nat.beq j 2) l (emit lo u (27*v) l)))))))
    (fun h _ go v l => go v (cond (Nat.ble (Nat.mul h v) u) (go (Nat.mul h v) l) l))

private def roots (j lo u : ℕ) (H : List ℕ) := walk j lo u H 2 []

private def place (x : ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ) [x] fun y ys r =>
    cond (Nat.ble y x) (cond (Nat.beq y x) (y :: ys) (x :: y :: ys)) (y :: r)

private def decreasing : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] fun x _ r => place x r

private def discard (j u g : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun n ns go g => forceNat (fee j u n) fun d =>
       cond (Nat.ble g d) (n :: ns) (go (Nat.sub g d))) l g

-- Beyond u, a possible pure power must reach the next Mersenne exponent.
private def gap (u : ℕ) : ℕ :=
  if u < 2^7 then u else if u < 2^13 then 2^13 else if u < 2^17 then 2^17
  else if u < 2^19 then 2^19 else if u < 2^31 then 2^31 else if u < 2^61 then 2^61
  else if u < 2^77 then 2^77 else u

private def tail (j u : ℕ) (H : List ℕ) : ℕ :=
  3 + 2*(H.length+j)*M/u + 4*M/gap u

private def remain : List ℕ → ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun h _ go n => cond (Nat.beq (Nat.mod n h) 0) (go (Nat.div n h)) (h :: go n))

private lemma nat_eqb (x y : ℕ) : Nat.beq x y = (x == y) := by
  induction x generalizing y with
  | zero => cases y <;> rfl
  | succ x ih =>
    cases y with
    | zero => rfl
    | succ y =>
      change Nat.beq x y = (x+1 == y+1)
      rw [ih]
      exact Bool.eq_iff_iff.mpr (by simp)

private lemma remain_cons (h : ℕ) (H : List ℕ) (n : ℕ) :
    remain (h :: H) n = cond ((n % h) == 0) (remain H (n / h)) (h :: remain H n) := by
  unfold remain
  simp only [nat_eqb]
  all_goals rfl

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: remain H n

private def left (j n : ℕ) : ℕ :=
  if n % 27 = 0 then j-3 else if n % 9 = 0 then j-2 else if n % 3 = 0 then j-1 else j

private abbrev Entry := ℕ × ℕ × ℕ × ℕ × List ℕ

private def scan (cuts : List Entry) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ => false) (fun _ go H j lo a b =>
    forceNat j fun j => forceNat lo fun lo =>
    forceNat a fun a => forceNat b fun b =>
    forceNat (Nat.div (Nat.mul 62 b) a) fun u => forceNat (Nat.max lo (Nat.div b a)) fun x =>
    let l := roots j x u H
    forceNat (Nat.div (Nat.mul a M) b) fun g => forceNat (tail j u H) fun t =>
    (Nat.ble 1 u && Nat.ble (u+1) (2^76) && Nat.ble (t+1) g) &&
      (discard j u (g-t) (decreasing l)).all fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        go (nextH H n) (left j n) n (Nat.sub (Nat.mul a n) b) (Nat.mul b (Nat.sub n 1))))

private lemma layer_rule (u n : ℕ) (r l : List ℕ) : layer u n r l =
    cond (Nat.ble n u) (cond (keep (n-1)) (n :: r) r) l := rfl

private lemma place_cons (x y : ℕ) (ys : List ℕ) :
    place x (y :: ys) = cond (Nat.ble y x) (cond (y == x) (y :: ys) (x :: y :: ys)) (y :: place x ys) := by
  unfold place
  simp only [nat_eqb]

private lemma decreasing_cons (x : ℕ) (xs : List ℕ) :
    decreasing (x :: xs) = place x (decreasing xs) := rfl

private lemma discard_cons (j u g n : ℕ) (ns : List ℕ) :
    discard j u g (n :: ns) = forceNat (fee j u n) (fun d =>
      cond (Nat.ble g d) (n :: ns) (discard j u (g-d) ns)) := rfl

private lemma walk_nil (j lo u v : ℕ) (l : List ℕ) :
    walk j lo u [] v l = emit lo u v (cond (j == 0) l
      (emit lo u (3*v) (cond (j == 1) l
        (emit lo u (9*v) (cond (j == 2) l (emit lo u (27*v) l)))))) := by
  unfold walk
  simp only [nat_eqb]

private lemma walk_cons (j lo u : ℕ) (h : ℕ) (H : List ℕ) (v : ℕ) (l : List ℕ) :
    walk j lo u (h :: H) v l =
      walk j lo u H v (cond (Nat.ble (h*v) u) (walk j lo u H (h*v) l) l) := rfl

private lemma emit_rule (lo u v : ℕ) (l : List ℕ) : emit lo u v l =
  forceNat (v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v) + 1) 0)) fun n =>
  forceNat (n%3) fun r => cond (r == 0)
    (layer u n (layer u (2*n) (layer u (4*n) (layer u (8*n) (layer u (16*n) (layer u (32*n) l l) l) l) l) l) l)
    (cond (r == 1)
      (layer u (2*n) (layer u (8*n) (layer u (32*n) l l) l) l)
      (layer u n (layer u (4*n) (layer u (16*n) l l) l) l)) := by
  unfold emit
  simp only [nat_eqb]
  all_goals rfl

private lemma scan_succ (cuts : List Entry) (k : ℕ) (H : List ℕ) (j lo a b : ℕ) :
    scan cuts (k+1) H j lo a b =
    (forceNat j fun j => forceNat lo fun lo =>
    forceNat a fun a => forceNat b fun b =>
    forceNat (62*b/a) fun u => forceNat (max lo (b/a)) fun x =>
    let l := roots j x u H
    forceNat (a*M/b) fun g => forceNat (tail j u H) fun t =>
    (Nat.ble 1 u && Nat.ble (u+1) (2^76) && Nat.ble (t+1) g) &&
      (discard j u (g-t) (decreasing l)).all fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1)))) := rfl

private lemma forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private lemma mem_place (x y : ℕ) (l : List ℕ) : y ∈ place x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [place]
  | cons n l ih =>
    rw [place_cons]
    by_cases h : n = x
    · subst n
      rw [Nat.ble_eq.mpr le_rfl]
      simp
    rw [show (n == x) = false by simpa using h]
    cases Nat.ble n x <;> simp [ih]
    tauto

private lemma mem_decreasing (y : ℕ) (l : List ℕ) : y ∈ decreasing l ↔ y ∈ l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [decreasing_cons,mem_place,ih]

private lemma place_sorted (x : ℕ) {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (place x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [place]
  | cons y l ih =>
    rw [place_cons]
    obtain ⟨ge,sorted⟩ := List.pairwise_cons.mp h
    by_cases le : y ≤ x
    · rw [Nat.ble_eq.mpr le,cond_true]
      cases (y == x)
      case true => exact h
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | mem
      · exact le
      · exact le_trans (ge z mem) le
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false]
      refine List.pairwise_cons.mpr ⟨?_,ih sorted⟩
      intro z hz
      rcases (mem_place _ _ _).mp hz with rfl|mem
      · exact le_of_not_ge le
      · exact ge z mem

private lemma sorted_decreasing (l : List ℕ) : (decreasing l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [decreasing]
  | cons x l ih => exact place_sorted x ih

private lemma discard_mem {n j u g : ℕ} {l : List ℕ} (order : l.Pairwise (· ≥ ·)) (mem : n ∈ l)
    (ge : g ≤ ((l.filter (fun x => n ≤ x)).map (fee j u)).sum) : n ∈ discard j u g l := by
  induction l generalizing g with
  | nil => simp at mem
  | cons x l ih =>
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp order
    have nx : n ≤ x := (List.mem_cons.mp mem).elim (fun e => e.le) (bound n)
    rw [discard_cons,forceNat_eq]
    by_cases done : g ≤ fee j u x
    · rw [Nat.ble_eq.mpr done,cond_true]
      exact mem
    rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp done),cond_false]
    simp [nx] at ge
    apply ih sorted _ (by omega)
    by_contra no
    have e := (List.mem_cons.mp mem).resolve_right no
    have empty : (l.filter fun y => n ≤ y) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨my,le⟩ := List.mem_filter.mp hy
      have yn := bound y my
      have : n = y := le_antisymm (of_decide_eq_true le) (e.symm ▸ yn)
      exact no (this.symm ▸ my)
    simp [empty] at ge
    exact done ge

private lemma screen_ok (m : ℕ) {p : ℕ} (hp : p.Prime) : screen m p = true := by
  change Nat.ble (Nat.gcd p m % p) 1 = true
  rw [Nat.ble_eq]
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m) with e|e
  · rw [e]; exact Nat.mod_le _ _
  · rw [e,Nat.mod_self]; decide

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({17,31,137,547} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([17,31,137,547] : List ℕ).contains p = false := by simpa using out
  change cond (screen 15796600294037956844985091438003776785454710833130209692714649699201264972258586644950260173576675246748640065901213561299849163276439036837866835909333113485215742914915133284613259020962671395492860334236721309940270575538338769703502447851755 p) (refine p) false = true
  simp only [screen_ok _ hp,cond_true,refine,no]
  simp

private lemma mem_layer {u n x : ℕ} {r l : List ℕ} :
    x ∈ layer u n r l ↔ (n ≤ u ∧ ((x = n ∧ keep (x-1) = true) ∨ x ∈ r)) ∨
      (¬n ≤ u ∧ x ∈ l) := by
  by_cases le : n ≤ u
  · simp only [layer_rule,Nat.ble_eq.mpr le,cond_true,le,not_true_eq_false,false_and,or_false,true_and]
    by_cases eq : x = n
    · subst n; cases keep (x-1) <;> simp
    · cases keep (n-1) <;> simp [eq]
  · simp [layer_rule,Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),le]

private lemma layer_old {x : ℕ} {r l : List ℕ} {u n : ℕ} (h : x ∈ l) (a : x ∈ r) :
    x ∈ layer u n r l := by
  rw [mem_layer]
  by_cases le : n ≤ u
  · exact Or.inl ⟨le,Or.inr a⟩
  · exact Or.inr ⟨le,h⟩

private lemma emit_old {x : ℕ} {l : List ℕ} (h : x ∈ l) (lo u v : ℕ) : x ∈ emit lo u v l := by
  simp only [emit_rule,forceNat_eq,cond_eq_ite]
  split_ifs <;> (repeat' apply layer_old h) <;> exact h

set_option maxHeartbeats 1500000 in
private lemma emit_new {x i v lo u : ℕ} (l : List ℕ)
    (e : x = 2^i * v) (lt : lo < x) (le : x ≤ u) (small : u < 64 * (lo+1))
    (allowed : keep (x-1) = true) (res : x%3 ≠ 1) : x ∈ emit lo u v l := by
  have pos : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at e; omega)
  let r := cond (Nat.ble v lo) (Nat.log2 (lo/v)+1) 0
  have rv : r ≤ i := by
    unfold r
    by_cases le : v ≤ lo
    · rw [Nat.ble_eq.mpr le,cond_true]
      exact (Nat.log2_lt (Nat.div_pos le pos).ne').mpr ((Nat.div_lt_iff_lt_mul pos).mpr (lt.trans_eq e))
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false]
      omega
  let n := v <<< r
  have high : lo < n := by
    unfold n r
    by_cases le : v ≤ lo
    · rw [Nat.ble_eq.mpr le,cond_true,Nat.shiftLeft_eq,mul_comm]
      exact (Nat.div_lt_iff_lt_mul pos).mp ((Nat.log2_lt (Nat.div_pos le pos).ne').mp (by omega))
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false,Nat.shiftLeft_zero]
      omega
  have rep : x = 2^(i-r) * n := by
    rw [show n = v <<< r from rfl,Nat.shiftLeft_eq,mul_comm v,← mul_assoc,← pow_add,Nat.sub_add_cancel rv,e]
  have cap : i-r ≤ 5 := by
    by_contra! bad
    have : 2^6*n ≤ x := by rw [rep]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bad)
    omega
  rw [emit_rule,forceNat_eq,forceNat_eq]
  generalize hn : v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v)+1) 0) = y
  change n = y at hn
  subst y
  simp only [cond_eq_ite,beq_iff_eq]
  split_ifs <;> simp only [mem_layer,allowed,and_true] <;>
    interval_cases i-r <;> norm_num at rep <;> omega

private lemma walk_old {x : ℕ} {l : List ℕ} (mem : x ∈ l) (j lo u : ℕ) (H : List ℕ) (v : ℕ) :
    x ∈ walk j lo u H v l := by
  induction H generalizing v l with
  | nil =>
    rw [walk_nil]
    apply emit_old
    cases (j == 0) <;> simp only [cond_true,cond_false]
    · apply emit_old
      cases (j == 1) <;> simp only [cond_true,cond_false]
      · apply emit_old
        cases (j == 2) <;> simp only [cond_true,cond_false]
        · exact emit_old mem _ _ _
        · exact mem
      · exact mem
    · exact mem
  | cons h H ih =>
    rw [walk_cons]
    apply ih
    cases Nat.ble (h*v) u <;> simp only [cond_false,cond_true]
    · exact mem
    · exact ih mem _

private lemma walk_new {j lo u x : ℕ} {H : List ℕ} (cap : j ≤ 3)
    (good : ∀ h ∈ H, Nat.Prime h) (lt : lo < x) (le : x ≤ u) (small : u < 64 * (lo+1))
    (allowed : keep (x-1) = true) (res : x%3 ≠ 1) (l : List ℕ) {b v i : ℕ}
    (rep : x = 2^i * (b*v)) (dv : v ∣ 3^j * H.prod) : x ∈ walk j lo u H b l := by
  induction H generalizing v b l with
  | nil =>
    simp only [List.prod_nil,mul_one] at dv
    obtain ⟨k,le',rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dv
    rw [walk_nil]
    by_cases zero : k = 0
    · apply emit_new _ (i := i) _ lt le small allowed res
      simpa [zero] using rep
    · rw [show (j == 0) = false by simp; omega,cond_false]
      apply emit_old
      by_cases one : k = 1
      · apply emit_new _ (i := i) _ lt le small allowed res
        simpa [one,mul_comm b] using rep
      · rw [show (j == 1) = false by simp; omega,cond_false]
        apply emit_old
        by_cases two : k = 2
        · apply emit_new _ (i := i) _ lt le small allowed res
          rw [two,show (3:ℕ)^2 = 9 by decide,mul_comm b] at rep
          exact rep
        · have three : k = 3 := by omega
          rw [show (j == 2) = false by simp; omega,cond_false]
          apply emit_old
          apply emit_new _ (i := i) _ lt le small allowed res
          rw [three,show (3:ℕ)^3 = 27 by decide,mul_comm b] at rep
          exact rep
  | cons h H ih =>
    have ph := good h (by simp)
    have tg : ∀ q ∈ H, Nat.Prime q := fun q hq => good q (by simp [hq])
    have dv' : v ∣ h * (3^j * H.prod) := by
      simpa only [List.prod_cons,mul_left_comm (3^j) h] using dv
    rw [walk_cons]
    by_cases d : h ∣ v
    · obtain ⟨w,rfl⟩ := d
      have e : x = 2^i * (h*b*w) := by rw [rep]; ring
      have hi : h*b ≤ u := le_trans (Nat.le_of_dvd (by omega : 0 < x)
        (show h*b ∣ x by rw [e]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)) le
      rw [Nat.ble_eq.mpr hi,cond_true]
      exact walk_old (ih tg l e (Nat.dvd_of_mul_dvd_mul_left ph.pos dv')) _ _ _ _ _
    · exact ih tg _ rep ((ph.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv')

private lemma remain_mem {c n : ℕ} {H : List ℕ} (hc : c ∈ remain H n) : c ∈ H := by
  induction H generalizing n with
  | nil => simp [remain] at hc
  | cons p H ih =>
    rw [remain_cons] at hc
    cases test : ((n%p) == 0) <;> rw [test] at hc
    · rcases List.mem_cons.mp hc with rfl | mem
      · exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ (ih mem)
    · exact List.mem_cons_of_mem _ (ih hc)

private lemma remain_bound {H : List ℕ} (ok : ∀ p ∈ H, Nat.Prime p)
    {c n : ℕ} (hn : 0 < n) :
    H.count c ≤ n.factorization c + (remain H n).count c := by
  induction H generalizing n with
  | nil => simp
  | cons p H ih =>
    have pp := ok p (by simp)
    have good : ∀ q ∈ H, Nat.Prime q := fun q h => ok q (List.mem_cons_of_mem _ h)
    rw [remain_cons,List.count_cons]
    by_cases d : n % p = 0
    · have div := Nat.dvd_of_mod_eq_zero d
      have pos := Nat.div_pos (Nat.le_of_dvd hn div) pp.pos
      have recu := ih good pos
      have eq := congrArg (fun f : ℕ →₀ ℕ => f c)
        (Nat.factorization_mul pp.ne_zero pos.ne')
      rw [Nat.mul_div_cancel' div, pp.factorization] at eq
      simp only [Finsupp.add_apply,Finsupp.single_apply] at eq
      simp only [d,show (0 == (0:ℕ)) = true by decide,cond_true,beq_iff_eq]
      omega
    · have recu := ih good hn
      have no : ((n%p) == 0) = false := by simpa using d
      rw [no,cond_false,List.count_cons]
      omega

private lemma count_dvd (H : List ℕ) (p : ℕ) : p ^ H.count p ∣ H.prod := by
  induction H with
  | nil => simp
  | cons q H ih =>
    by_cases h : q = p
    · subst q
      rw [List.count_cons_self,pow_succ',List.prod_cons]
      exact Nat.mul_dvd_mul_left _ ih
    · rw [List.count_cons,if_neg (by simpa using h : ¬ (q == p) = true),Nat.add_zero,List.prod_cons]
      exact dvd_mul_of_dvd_right ih _

private lemma sum_count (H : List ℕ) (D : Finset ℕ) : ∑ c ∈ D, H.count c ≤ H.length := by
  induction H with
  | nil => simp
  | cons q H ih =>
    simp only [List.count_cons,beq_iff_eq,sum_add_distrib,List.length_cons]
    have : (∑ c ∈ D, if q = c then 1 else 0 : ℕ) ≤ 1 := by simp; split <;> decide
    omega

private def Supported (j : ℕ) (H : List ℕ) (n : ℕ) : Prop :=
  n.factorization 3 ≤ j ∧ ∀ c : ℕ, c.Prime → 3 < c → n.factorization c ≤ H.count c

private lemma odd_part {j n : ℕ} {H : List ℕ}
    (hn : 0 < n) (even : 2 ∣ n)
    (supp : Supported j H n) :
    ∃ v, v ∣ 3^j * H.prod ∧ ∃ i : ℕ, n = 2^i * (2*v) := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have dv : v ∣ n := eq ▸ dvd_mul_left _ _
  have seed : v ∣ 3^j * H.prod := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p i hp hi
    by_cases h0 : i = 0
    · simp [h0]
    have pi : p ∣ v := dvd_trans (dvd_pow_self p h0) hi
    have small := (hp.pow_dvd_iff_le_factorization hn.ne').mp (dvd_trans hi dv)
    by_cases h : p = 2
    · subst p; exact (odd.not_two_dvd_nat pi).elim
    by_cases h3 : p = 3
    · subst p; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (small.trans supp.1)) _
    have := hp.two_le
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (small.trans (supp.2 p hp (by omega)))).trans
      (count_dvd H p)) _
  refine ⟨v,seed,?_⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at eq; exact (odd.not_two_dvd_nat (eq ▸ even)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ,mul_assoc]⟩

private lemma root_mem {lo u j p : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({17,31,137,547} : Finset ℕ))
    (even : 2 ∣ p+1) (supp : Supported j H (p+1))
    (lt : lo < p+1) (le : p+1 ≤ u) (small : u < 64 * (lo+1)) :
    p+1 ∈ roots j lo u H := by
  obtain ⟨v,hv,i,e⟩ := odd_part (by omega) even supp
  have res : (p+1)%3 ≠ 1 := by
    intro h
    have d : 3 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp d with e|e <;> omega
  exact walk_new cap good lt le small (by simpa using keep_ok hp out) res [] e hv

private def W (n : ℕ) : ℚ := 2 / (n : ℚ)

private structure State (j : ℕ) (H : List ℕ) (lo a b : ℕ) (P : Finset ℕ) : Prop where
  cap : j ≤ 3
  ternary : ∑ p ∈ P, (p+1).factorization 3 ≤ j
  good : ∀ h ∈ H, Nat.Prime h
  simple : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ lo < p+1
  supply : ∀ c : ℕ, Nat.Prime c → 3 < c →
    (∑ p ∈ P, (p+1).factorization c) ≤ H.count c + if c ∈ P then 1 else 0
  separate : ∀ h ∈ H, h ∉ P
  high : ∀ h, h ∈ P ∨ h ∈ H → 3 < h
  pos : 0 < a ∧ a < b
  small : (1 - (a : ℚ) / b) * (∏ p ∈ P, A p) < 1
  big : 1 ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) * (∏ p ∈ P, A p)

variable {j lo a b : ℕ} {H : List ℕ} {P : Finset ℕ}

private lemma State.even (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P) : 2 ∣ p+1 := by
  obtain ⟨k,h⟩ := (s.simple p hp).1.odd_of_ne_two (s.simple p hp).2.1
  exact ⟨k+1, by omega⟩

private lemma State.lower (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P) :
    max lo (b/a) < p+1 := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have aq : (a : ℚ) < b := by exact_mod_cast ab
  have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr aq.le)
  have h : (1 - (a : ℚ) / b) * A p < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ non) s.small
    rw [← prod_singleton A p]
    exact prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hp)
      (fun _ _ => by unfold A; positivity) (fun q _ _ => le_add_of_nonneg_right (by positivity))
  unfold A at h
  field_simp at h
  refine max_lt (s.simple p hp).2.2 ((Nat.div_lt_iff_lt_mul ap).mpr ?_)
  have : (b : ℚ) < ((p : ℚ)+1)*a := by nlinarith
  exact_mod_cast this

private lemma State.remove (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P)
    (first : ∀ q ∈ P, p ≤ q) :
    State (left j (p+1)) (nextH H (p+1)) (p+1) (a*(p+1)-b) (b*(p+1-1)) (P.erase p) := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have gt : b < a*(p+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ap).mp (lt_of_le_of_lt (le_max_right _ _) (s.lower hp))
  have eq : 1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1)) = (1 - (a : ℚ)/b) * A p := by
    rw [Nat.add_sub_cancel,Nat.cast_sub gt.le]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,A]
    field_simp
    ring
  have cross : (1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1))) * (∏ q ∈ P.erase p, A q) =
      (1 - (a : ℚ)/b) * (∏ q ∈ P, A q) := by rw [eq,mul_assoc,mul_prod_erase _ _ hp]
  constructor
  · have := s.cap
    unfold left
    split_ifs <;> omega
  · have t := s.ternary
    rw [← add_sum_erase P _ hp] at t
    have := s.cap
    unfold left
    split_ifs with full nine three
    · have div : 3^3 ∣ p+1 := Nat.dvd_of_mod_eq_zero full
      have ge := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
      omega
    · have div : 3^2 ∣ p+1 := Nat.dvd_of_mod_eq_zero nine
      have ge := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
      omega
    · have div : 3 ∣ p+1 := Nat.dvd_of_mod_eq_zero three
      have ge := (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega : p+1 ≠ 0) div
      omega
    · omega
  · intro h hh
    rw [nextH,Nat.add_sub_cancel,List.mem_cons] at hh
    rcases hh with rfl | mem
    · exact (s.simple _ hp).1
    · exact s.good _ (remain_mem mem)
  · intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,n2,_⟩ := s.simple q mem
    exact ⟨pr,n2,by have := first q mem; omega⟩
  · intro c pc gt
    have bound := s.supply c pc gt
    rw [← add_sum_erase P _ hp] at bound
    have saved := remain_bound (c := c) (n := p+1) s.good (by omega)
    simp only [nextH,Nat.add_sub_cancel,List.count_cons,beq_iff_eq,mem_erase]
    by_cases e : p = c
    · subst c; rw [if_pos hp] at bound; simp; omega
    · rw [if_neg e]
      by_cases hc : c ∈ P
      · rw [if_pos hc] at bound
        rw [if_pos (And.intro (Ne.symm e) hc)]; omega
      · rw [if_neg hc] at bound
        rw [if_neg (fun h => hc h.2)]; omega
  · intro h hh mem
    rw [nextH,Nat.add_sub_cancel,List.mem_cons] at hh
    rcases hh with rfl | old
    · exact (mem_erase.mp mem).1 rfl
    exact s.separate _ (remain_mem old) (mem_of_mem_erase mem)
  · intro h hh
    apply s.high
    rcases hh with mem | mem
    · exact Or.inl (mem_of_mem_erase mem)
    rw [nextH,Nat.add_sub_cancel,List.mem_cons] at mem
    rcases mem with rfl | old
    · exact Or.inl hp
    exact Or.inr (remain_mem old)
  · rw [Nat.add_sub_cancel]
    have := Nat.mul_lt_mul_of_pos_right ab (show 0 < p+1 by omega)
    rw [Nat.mul_add b,Nat.mul_one] at this
    omega
  · rw [cross]; exact s.small
  · rw [mul_assoc,cross,← mul_assoc]; exact s.big

private lemma State.step (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (d : c ∣ p+1) : 2*c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  have both := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  exact Nat.le_of_dvd (by omega) both

private lemma State.root (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P)
    (none : ∀ c ∈ P, ¬c ∣ p+1) : Supported j H (p+1) := by
  refine ⟨(single_le_sum (f := fun x : ℕ => (x+1).factorization 3) (fun _ _ => Nat.zero_le _) hp).trans s.ternary,?_⟩
  intro c pc gt
  by_cases h : c ∈ P
  · rw [Nat.factorization_eq_zero_of_not_dvd (none c h)]; exact Nat.zero_le _
  have bnd := s.supply c pc gt
  rw [if_neg h,Nat.add_zero] at bnd
  exact (single_le_sum (f := fun x : ℕ => (x+1).factorization c)
    (fun _ _ => Nat.zero_le _) hp).trans bnd

private lemma rate_bounds (j p : ℕ) : 96 ≤ rate j p ∧ rate j p ≤ 672 := by
  simp only [rate,cond_eq_ite]
  split_ifs <;> decide

private lemma rate_low {p : ℕ} (fail : keep (2*p-1) = false) : rate 0 p ≤ 168 := by
  simp only [rate,beq_self_eq_true,fail,cond_true,cond_false]
  simp only [cond_eq_ite]
  split_ifs <;> decide

private lemma State.one_mod_three (s : State j H lo a b P) (z : j = 0) {p : ℕ} (hp : p ∈ P) :
    p % 3 = 1 := by
  have ne : ¬3 ∣ p := by
    intro d
    rcases (Nat.dvd_prime (s.simple p hp).1).mp d with h|h
    · omega
    · have := s.high p (Or.inl hp); omega
  have nd : ¬3 ∣ p+1 := by
    intro d
    have bd := (single_le_sum (f := fun x : ℕ => (x+1).factorization 3)
      (fun _ _ => Nat.zero_le _) hp).trans s.ternary
    have := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1 ≠ 0) d
    omega
  omega

private lemma State.successor (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (out : p ∉ ({17,31,137,547} : Finset ℕ)) (d : c ∣ p+1) :
    (672 + rate j p) * c ≤ rate j c * (p+1) := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  obtain ⟨v,eq⟩ := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  have e : p+1 = 2*v*c := by rw [eq,mul_right_comm]
  have live : keep p = true := keep_ok (s.simple p hp).1 out
  have pos : 0 < v := by by_contra! h; rw [show v = 0 by omega,mul_zero] at eq; omega
  rw [e,← mul_assoc]
  apply Nat.mul_le_mul_right
  have hi := (rate_bounds j p).2
  have lo := (rate_bounds j c).1
  by_cases z : j = 0
  · subst j
    have residue : v % 3 = 1 := by
      have h := congrArg (· % 3) e
      rw [Nat.add_mod,Nat.mul_mod (2*v) c, Nat.mul_mod 2 v, s.one_mod_three rfl hp,
        s.one_mod_three rfl hc, mul_one] at h
      omega
    by_cases h : 7 ≤ v
    · exact le_trans (by omega : 672 + rate 0 p ≤ 96*14) (Nat.mul_le_mul lo (by omega))
    have : v = 1 ∨ v = 4 := by omega
    rcases this with rfl|rfl
    · have ep : 2*c-1 = p := by omega
      conv_rhs => lhs; unfold rate
      simp only [beq_self_eq_true,cond_true,ep,live]
      cases f : keep (2*p-1)
      · have := rate_low f
        simp only [cond_false]; omega
      · simp only [cond_true]; omega
    · have ep : 8*c-1 = p := by omega
      conv_rhs => lhs; unfold rate
      simp only [beq_self_eq_true,cond_true,ep,live]
      by_cases f : keep (2*p-1) = true
      · simp only [f,cond_eq_ite]; split_ifs <;> omega
      · have := rate_low (Bool.eq_false_iff.mpr f)
        simp only [cond_eq_ite]; split_ifs <;> omega
  · have med : 224 ≤ rate j c := by
      simp only [rate,cond_eq_ite,beq_iff_eq,if_neg z]; split_ifs <;> omega
    by_cases h : 3 ≤ v
    · exact le_trans (by omega : 672 + rate j p ≤ 224*6) (Nat.mul_le_mul med (by omega))
    have : v = 1 ∨ v = 2 := by omega
    rcases this with rfl|rfl
    · have ep : 2*c-1 = p := by omega
      conv_rhs => lhs; unfold rate
      simp only [cond_eq_ite,beq_iff_eq,if_neg z,ep,live]; split_ifs <;> omega
    · have ep : 4*c-1 = p := by omega
      conv_rhs => lhs; unfold rate
      simp only [cond_eq_ite,beq_iff_eq,if_neg z,ep,live]; split_ifs <;> omega

private def loss (j n : ℕ) : ℚ :=
  (672+(rate j (n-1) : ℚ))/(672*n)

private def weight (j p : ℕ) : ℚ := (1 - loss j (p+1))⁻¹

private lemma le_W (j n : ℕ) (hn : 0 < n) : loss j n ≤ W n := by
  have hi : (rate j (n-1) : ℚ) ≤ 672 := by exact_mod_cast (rate_bounds j (n-1)).2
  simp only [loss,W]
  field_simp
  linarith

private lemma weight_pos (j p : ℕ) (hp : 2 ≤ p) : 0 < 1 - loss j (p+1) := by
  have small := le_W j (p+1) (by omega)
  have h : W (p+1) < 1 := by
    rw [W,div_lt_one (by positivity)]
    exact_mod_cast show 2 < p+1 by omega
  linarith

private lemma le_weight (j p : ℕ) (hp : 2 ≤ p) : A p ≤ weight j p := by
  have pos : 0 < p := by omega
  rw [weight,le_inv_comm₀ (by unfold A; positivity) (weight_pos j p hp)]
  have eq : (A p)⁻¹ = 1 - 1 / ((p : ℚ)+1) := by unfold A; field_simp; ring
  rw [eq]
  simp only [loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  apply sub_le_sub_left
  field_simp
  linarith [Nat.cast_nonneg (α := ℚ) (rate j p)]

private lemma weight_step {p c : ℕ} (hp : 2 ≤ p) (hc : 2 ≤ c)
    (step : (672+rate j p)*c ≤ rate j c*(p+1)) :
    A c * weight j p ≤ weight j c := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hc' : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  rw [weight,weight,← div_eq_mul_inv,div_le_iff₀ (weight_pos j p hp),inv_mul_eq_div,
    le_div_iff₀ (weight_pos j c hc)]
  have eq : A c * (1 - loss j (c+1)) = 1 - (rate j c : ℚ) / (672 * c) := by
    simp only [A,loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [eq]
  apply sub_le_sub_left
  simp only [loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  have h := (Nat.cast_le (α := ℚ)).mpr step
  push_cast at h
  field_simp
  linarith

private lemma path_loss (j : ℕ) (Q : Finset ℕ) (high : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, loss j (q+1)) ≤ (∏ q ∈ Q, weight j q)⁻¹ := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q np ih =>
    specialize ih (fun q hq => high q (mem_insert_of_mem hq))
    have hp := high p (mem_insert_self p Q)
    have eq : (weight j p)⁻¹ = 1 - loss j (p+1) := inv_inv _
    have pos := (weight_pos j p hp).le
    rw [sum_insert np,prod_insert np,mul_inv,eq]
    have nn : 0 ≤ ∑ q ∈ Q, loss j (q+1) := sum_nonneg (fun _ _ => by unfold loss; positivity)
    have pn : 0 ≤ loss j (p+1) := by unfold loss; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    nlinarith [mul_nonneg pn nn]

private lemma State.total_loss (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({17,31,137,547} : Finset ℕ)) :
    ∃ T : Finset ℕ,
      (∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) ∧
      (a : ℚ) / b ≤ 1 / (M : ℚ) + ∑ n ∈ T, loss j n := by
  classical
  have choose : ∀ p : ℕ, ∃ c : ℕ, (c ∈ P → c ∣ p+1) ∧ (c ∉ P → ∀ d ∈ P, ¬d ∣ p+1) := by
    intro p
    by_cases h : ∃ c ∈ P, c ∣ p+1
    · obtain ⟨c,hc,d⟩ := h
      exact ⟨c,fun _ => d,fun e => (e hc).elim⟩
    · exact ⟨2,fun h2 => ((s.simple _ h2).2.1 rfl).elim,fun _ d hd e => h ⟨d,hd,e⟩⟩
  choose f hf using choose
  let Q := P.filter fun p => f p ∉ P
  have high : ∀ p ∈ P, 2 ≤ p := fun p h => (s.simple p h).1.two_le
  have path : (∏ p ∈ P, A p) ≤ ∏ q ∈ Q, weight j q := by
    let R := P.filter fun p => f p ∈ P
    let Y := R.image f
    have incl : Y ⊆ P := by
      intro c hc
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp hp).2
    have inj : Set.InjOn f R := by
      intro p hp q hq e
      obtain ⟨pm,pc⟩ := mem_filter.mp hp
      obtain ⟨qm,qc⟩ := mem_filter.mp hq
      by_contra ne
      have pr := (s.simple _ pc).1
      have bnd := s.supply _ pr (s.high _ (Or.inl pc))
      have miss : f p ∉ H := fun mem => s.separate _ mem pc
      rw [List.count_eq_zero_of_not_mem miss,if_pos pc,← add_sum_erase P _ pm] at bnd
      have one := pr.factorization_pos_of_dvd (by omega : p+1 ≠ 0) ((hf p).1 pc)
      have two := pr.factorization_pos_of_dvd (by omega : q+1 ≠ 0) (e.symm ▸ (hf q).1 qc)
      have := single_le_sum (f := fun t : ℕ => (t+1).factorization (f p))
        (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm ne,qm⟩)
      omega
    have plus : ∀ p ∈ P, 0 < weight j p :=
      fun p hp => inv_pos.mpr (weight_pos j p (high p hp))
    have hpos : 0 < ∏ p ∈ R, weight j p := prod_pos (fun p hp => plus p (mem_filter.mp hp).1)
    apply (mul_le_mul_iff_left₀ hpos).mp
    have split : (∏ q ∈ Q, weight j q) * (∏ p ∈ R, weight j p) = ∏ p ∈ P, weight j p := by
      rw [mul_comm]; exact prod_filter_mul_prod_filter_not P (fun p => f p ∈ P) _
    rw [split,← prod_sdiff incl (f := A),← prod_sdiff incl (f := weight j),mul_assoc]
    refine mul_le_mul ?_ ?_ (by unfold A; positivity) ?_
    · exact prod_le_prod (fun _ _ => by unfold A; positivity)
        (fun p hp => le_weight j p (high p (mem_sdiff.mp hp).1))
    · unfold Y
      rw [prod_image inj,prod_image inj,← prod_mul_distrib]
      apply prod_le_prod
      · exact fun p hp => mul_nonneg (by unfold A; positivity) (plus p (mem_filter.mp hp).1).le
      intro p hp
      obtain ⟨mem,here⟩ := mem_filter.mp hp
      exact weight_step (high p mem) (high _ here) (s.successor mem here (out p mem) ((hf p).1 here))
    · exact prod_nonneg fun p hp => (plus p (mem_sdiff.mp hp).1).le
  refine ⟨Q.image (· + 1),?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨mem,out⟩ := mem_filter.mp hp
    exact ⟨p,mem,rfl,s.root mem ((hf p).2 out)⟩
  · rw [sum_image (fun x _ y _ e => Nat.add_right_cancel e)]
    have ge := path_loss j Q (fun q h => high _ (mem_filter.mp h).1)
    obtain ⟨ap,ab⟩ := s.pos
    have bp : 0 < b := by omega
    have mp : 0 < M := by decide
    have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast ab.le))
    have bpq : 0 < ∏ q ∈ Q, weight j q := by
      apply prod_pos
      intro q hq
      exact inv_pos.mpr (weight_pos j q (high q (mem_filter.mp hq).1))
    have loss : (∏ q ∈ Q, weight j q)⁻¹ ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) := by
      rw [inv_eq_one_div,div_le_iff₀ bpq]
      exact s.big.trans (mul_le_mul_of_nonneg_left path (mul_nonneg (by positivity) non))
    have nn : 0 ≤ (1 / (M : ℚ)) * ((a : ℚ) / b) := by positivity
    linarith

private lemma roundup {n d : ℕ} (hd : 0 < d) :
    (n : ℚ) / d ≤ ((↑(n/d+1) : ℚ)) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show n ≤ (n/d+1)*d by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hd).le)

private lemma dyad_sum {v u : ℕ} (hu : 0 < u) (T : Finset ℕ) (le : ∀ n ∈ T, u ≤ n)
    (form : ∀ n ∈ T, ∃ i : ℕ, n = 2^i * v) : ∑ n ∈ T, W n ≤ 4 / (u : ℚ) := by
  induction T using Finset.induction_on_min generalizing u with
  | empty => simp; positivity
  | insert n T lt ih =>
    have hn := le n (mem_insert_self n T)
    have pos : 0 < n := by omega
    obtain ⟨i,hi⟩ := form n (mem_insert_self n T)
    have next : ∀ m ∈ T, 2*n ≤ m := by
      intro m hm
      obtain ⟨j,hj⟩ := form m (mem_insert_of_mem hm)
      have big : i+1 ≤ j := by
        by_contra! bad
        apply (not_le_of_gt (lt m hm))
        rw [hi,hj]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hi,hj,← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) big)
    have key := ih (by omega : 0 < 2*n) next (fun m hm => form _ (mem_insert_of_mem hm))
    rw [sum_insert (fun h => (lt_irrefl n) (lt n h))]
    refine le_trans (add_le_add_right key _) (le_trans (b := 4/(n : ℚ)) ?_ ?_)
    · simp only [W,Nat.cast_mul,Nat.cast_ofNat]; exact le_of_eq (by ring)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hn)

private def debit (u n : ℕ) : ℚ :=
  if n = 1 <<< n.log2 then (if u < n then W n else 0) else 2 / (u : ℚ)

private lemma gap_pos {u : ℕ} (hu : 0 < u) : 0 < gap u := by
  unfold gap
  split_ifs <;> omega

private lemma gap_le {u p i : ℕ} (hp : p.Prime) (big : u < p+1) (pure : p+1 = 2^i) :
    gap u ≤ p+1 := by
  have range : i ≤ 7 ∨ i = 13 ∨ i = 17 ∨ i = 19 ∨ i = 31 ∨ i = 61 ∨ 77 ≤ i := by
    by_cases hi : i < 77
    · have tests : ∀ k : Fin 77, screen 1398854151304482494284003967419455746385862059051 (2^k.val-1) = true →
          k.val ≤ 7 ∨ k.val = 13 ∨ k.val = 17 ∨ k.val = 19 ∨ k.val = 31 ∨ k.val = 61 ∨ 77 ≤ k.val := by
        decide +kernel
      apply tests ⟨i,hi⟩
      change screen _ (2^i-1) = true
      rw [← pure,Nat.add_sub_cancel]
      exact screen_ok _ hp
    · omega
  have admissible : p+1 ≤ 2^7 ∨ p+1 = 2^13 ∨ p+1 = 2^17 ∨ p+1 = 2^19 ∨ p+1 = 2^31 ∨
      p+1 = 2^61 ∨ 2^77 ≤ p+1 := by
    rw [pure]
    rcases range with h|rfl|rfl|rfl|rfl|rfl|h
    · exact Or.inl (Nat.pow_le_pow_right (by decide) h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
  unfold gap
  split_ifs <;> omega

private lemma credit_sum (s : State j H lo a b P) {T : Finset ℕ}
    (prop : ∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) {u : ℕ} (hu : 0 < u) :
    ∑ n ∈ T, debit u n ≤ 2*((H.length : ℚ)+j) / (u : ℚ) + 4/(gap u : ℚ) := by
  classical
  let X := T.filter fun n => n ≠ 1 <<< n.log2
  let F := X.filter fun n => ∃ h ∈ H, h ∣ n
  let G := X.filter fun n => ¬∃ h ∈ H, h ∣ n
  have sub : X ⊆ T := filter_subset _ _
  have first : F.card ≤ H.length := by
    have indiv : F.card ≤ ∑ n ∈ F, ∑ c ∈ H.toFinset, n.factorization c := by
      rw [show F.card = ∑ _n ∈ F, 1 by simp]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
      obtain ⟨c,hc,d⟩ := (mem_filter.mp hn).2
      have lo := (s.good c hc).factorization_pos_of_dvd (by omega : p+1 ≠ 0) d
      exact le_trans lo (single_le_sum (f := fun t => (p+1).factorization t)
        (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hc))
    rw [sum_comm] at indiv
    refine indiv.trans (le_trans (sum_le_sum ?_) (sum_count H H.toFinset))
    intro c hc
    have mem := List.mem_toFinset.mp hc
    have bound := s.supply c (s.good c mem) (s.high _ (Or.inr mem))
    rw [if_neg (s.separate c mem),Nat.add_zero] at bound
    have incl : F ⊆ P.image (·+1) := by
      intro n hn
      obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
      exact mem_image_of_mem _ hp
    refine (sum_le_sum_of_subset incl).trans ?_
    rw [sum_image (fun p _ q _ e => Nat.add_right_cancel e)]
    exact bound
  have second : G.card ≤ j := by
    have div : ∀ n ∈ G, 3 ∣ n := by
      intro n hn
      obtain ⟨mem,no⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n (sub mem)
      by_contra fail
      have pure : Supported 0 [] (p+1) := by
        refine ⟨by rw [Nat.factorization_eq_zero_of_not_dvd fail],?_⟩
        intro c pc gt
        rw [List.count_nil]
        by_cases d : c ∣ p+1
        · have pos := pc.factorization_pos_of_dvd (by omega : p+1 ≠ 0) d
          have lim := supp.2 c pc gt
          have miss : c ∉ H := fun h => no ⟨c,h,d⟩
          rw [List.count_eq_zero_of_not_mem miss] at lim
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd d]
      obtain ⟨v,hv,i,eq⟩ := odd_part (by omega) (s.even hp) pure
      simp at hv
      subst v
      rw [mul_one,← pow_succ] at eq
      have bad := (mem_filter.mp mem).2
      exact bad (by rw [eq,Nat.shiftLeft_eq,one_mul,Nat.log2_two_pow])
    let D := P.filter fun p => 3 ∣ p+1
    have card : G.card ≤ D.card := by
      refine card_le_card_of_injOn (fun n => n-1) ?_ ?_
      · intro n hn
        obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
        simpa using (show p ∈ D from mem_filter.mpr ⟨hp,div _ hn⟩)
      · intro n hn m hm e
        obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
        obtain ⟨q,hq,rfl,_⟩ := prop m (sub (mem_filter.mp hm).1)
        simpa using congrArg Nat.succ e
    refine card.trans (le_trans ?_ s.ternary)
    calc D.card = ∑ _p ∈ D, 1 := by simp
         _ ≤ ∑ p ∈ D, (p+1).factorization 3 := by
           exact sum_le_sum fun p hp => (by decide : Nat.Prime 3).factorization_pos_of_dvd
             (by omega) (mem_filter.mp hp).2
         _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have len : X.card ≤ H.length+j := by
    have eq : F.card + G.card = X.card := card_filter_add_card_filter_not _
    omega
  rw [← sum_filter_add_sum_filter_not T (fun n => n ≠ 1 <<< n.log2)]
  apply add_le_add
  · change ∑ n ∈ X, debit u n ≤ _
    calc ∑ n ∈ X, debit u n = ∑ _n ∈ X, 2/(u : ℚ) := by
           exact sum_congr rfl fun n hn => if_neg (mem_filter.mp hn).2
         _ = 2*(X.card : ℚ)/u := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := by gcongr; exact_mod_cast len
  · simp only [not_ne_iff]
    let Y := T.filter fun n => n = 1 <<< n.log2
    calc ∑ n ∈ Y, debit u n = ∑ n ∈ Y, if u < n then W n else 0 := by
           exact sum_congr rfl fun n hn => if_pos (mem_filter.mp hn).2
         _ ≤ _ := by
           rw [← sum_filter]
           apply dyad_sum (v := 1) (gap_pos hu)
           · intro n hn
             obtain ⟨ny,big⟩ := mem_filter.mp hn
             obtain ⟨nt,form⟩ := mem_filter.mp ny
             obtain ⟨p,mem,rfl,_⟩ := prop n nt
             exact gap_le (i := (p+1).log2) (s.simple p mem).1 big (by simpa [Nat.shiftLeft_eq] using form)
           intro n hn
           refine ⟨n.log2,?_⟩
           simpa [Nat.shiftLeft_eq] using (mem_filter.mp (mem_filter.mp hn).1).2

private lemma short_bound (j : ℕ) {u n : ℕ} (hu : 0 < u) (hn : 0 < n) (le : n ≤ u) :
    (loss j n - debit u n) * (M : ℚ) ≤ fee j u n := by
  let k := rate j (n-1)
  have raw : loss j n * (M : ℚ) ≤ (↑((672+k)*M/(672*n)+1) : ℚ) := by
    refine le_trans (le_of_eq ?_) (roundup (n := (672+k)*M) (show 0 < 672*n by omega))
    simp only [loss,k,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [sub_mul]
  by_cases e : n = 1 <<< n.log2
  · simpa only [fee,k,debit,if_pos e,if_neg (not_lt.mpr le),beq_iff_eq.mpr e,cond_true,
      Nat.sub_zero,zero_mul,sub_zero] using raw
  · have a : (↑(2*M/u) : ℚ) ≤ 2/(u : ℚ) * M := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2*M) u
    simp only [fee,debit,if_neg e,beq_eq_false_iff_ne.mpr e,cond_false]
    refine le_trans (sub_le_sub raw a) (sub_le_iff_le_add.mpr ?_)
    exact_mod_cast (show (672+k)*M/(672*n)+1 ≤ (672+k)*M/(672*n)+1 - 2*M/u + 2*M/u by omega)

private lemma list_cost (j : ℕ) {u : ℕ} (hu : 0 < u) (l : List ℕ) (X : Finset ℕ) (sub : ∀ n ∈ X, n ∈ l)
    (pos : ∀ n ∈ X, 0 < n ∧ n ≤ u) :
    (∑ n ∈ X, (loss j n - debit u n)) * (M : ℚ) ≤ ((l.map fun n => fee j u n).sum : ℕ) := by
  induction l generalizing X with
  | nil =>
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn => by simpa using sub n hn)
    simp [this]
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    by_cases h : n ∈ X
    · have key := ih (X.erase n) (fun m hm => (List.mem_cons.mp (sub m (mem_of_mem_erase hm))).resolve_left
        (mem_erase.mp hm).1) (fun _ hm => pos _ (mem_of_mem_erase hm))
      rw [← add_sum_erase X (fun n => loss j n - debit u n) h,add_mul]
      refine add_le_add ?_ key
      exact short_bound j hu (pos n h).1 (pos n h).2
    · refine le_trans (ih X ?_ pos) (le_add_of_nonneg_left (by positivity))
      intro m hm
      exact (List.mem_cons.mp (sub m hm)).resolve_left (fun e => h (e ▸ hm))

private lemma State.threshold (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({17,31,137,547} : Finset ℕ))
    {u : ℕ} (hu : 0 < u) (l : List ℕ)
    (contains : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l) :
    a*M/b ≤ tail j u H + (l.map fun n => fee j u n).sum := by
  obtain ⟨T,prop,hLoss⟩ := s.total_loss out
  have mp : 0 < M := by decide
  have bp : 0 < b := lt_trans s.pos.1 s.pos.2
  let V := fun n => loss j n - debit u n
  have ht := credit_sum s prop hu
  have decomp : (a : ℚ) / b ≤ 1 / (M : ℚ) + (∑ n ∈ T, debit u n) + ∑ n ∈ T.filter (fun n => ¬u < n), V n := by
    refine hLoss.trans ?_
    rw [add_assoc,add_le_add_iff_left]
    have eq : (∑ n ∈ T, loss j n) = (∑ n ∈ T, debit u n) + ∑ n ∈ T, V n := by
      simp [V,sum_sub_distrib]
    rw [eq,add_le_add_iff_left,← sum_filter_add_sum_filter_not T (fun n => u < n)]
    refine add_le_of_nonpos_left (sum_nonpos ?_)
    intro n hn
    obtain ⟨mem,big⟩ := mem_filter.mp hn
    apply sub_nonpos.mpr
    refine le_trans (le_W j n (by omega)) ?_
    unfold debit
    split
    · simp
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast big.le)
  have hs : (∑ n ∈ T.filter (fun n => ¬ u < n), V n) * (M : ℚ) ≤
      ((l.map fun n => fee j u n).sum : ℕ) := by
    apply list_cost j hu
    · intro n hn
      obtain ⟨mem,le⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact contains _ hp supp (le_of_not_gt le)
    · intro n hn
      obtain ⟨p,_,rfl,_⟩ := prop n (mem_filter.mp hn).1
      exact ⟨by omega,le_of_not_gt (mem_filter.mp hn).2⟩
  have tf : (2*((H.length : ℚ)+j) / u + 4/(gap u : ℚ)) * M + 1 ≤ (tail j u H : ℚ) := by
    have h := roundup (n := 2*(H.length+j)*M) hu
    have r := roundup (n := 4*M) (gap_pos hu)
    unfold tail
    push_cast at h r ⊢
    rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
    linarith
  have fl : (↑(a*M/b) : ℚ) ≤ (a : ℚ)/b * M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*M) b
  have hl := mul_le_mul_of_nonneg_right decomp (by positivity : (0 : ℚ) ≤ M)
  have tt := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℚ) ≤ M)
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0)] at hl
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_add]
  linarith

private def excluded (e : Entry) : Prop :=
  ∀ X, State e.2.2.2.1 e.2.2.2.2 e.1 e.2.1 e.2.2.1 X →
    (∀ p ∈ X, p ∉ ({17,31,137,547} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({17,31,137,547} : Finset ℕ))
    (pass : scan cuts k H j lo a b = true) : False := by
  induction k generalizing H j lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 62*b/a
    let l := roots j (max lo (b/a)) u H
    rw [scan_succ,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq] at pass
    change ((Nat.ble 1 u && Nat.ble (u+1) (2^76) && Nat.ble (tail j u H+1) (a*M/b)) &&
      (discard j u (a*M/b-tail j u H) (decreasing l)).all (fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1))))) = true at pass
    obtain ⟨check,branches⟩ := Bool.and_eq_true_iff.mp pass
    simp only [Bool.and_eq_true_iff,Nat.ble_eq] at check
    obtain ⟨⟨hu,_⟩,low⟩ := check
    have small : u < 64 * (max lo (b/a)+1) := by
      have pos := s.pos.1
      have high : b < (max lo (b/a)+1)*a := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [mul_assoc]
      omega
    have inside : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l := by
      intro p hp sup le
      exact root_mem s.cap s.good (s.simple p hp).1 (by have := s.high p (Or.inl hp); omega) (out p hp) (s.even hp) sup (s.lower hp) le small

    have some_small : ∃ p ∈ P, p+1 ≤ u := by
      by_contra! h
      have key := s.threshold out hu [] (fun p hp _ le => (not_le_of_gt (h p hp) le).elim)
      exact (not_le_of_gt low) (by simpa using key)
    obtain ⟨q,hq,lq⟩ := some_small
    have ne : P.Nonempty := ⟨q,hq⟩
    let p := P.min' ne
    have hp : p ∈ P := P.min'_mem ne
    have first : ∀ r ∈ P, p ≤ r := fun r hr => min'_le P _ hr
    have sup : Supported j H (p+1) := by
      apply s.root hp
      intro c hc d
      have hh := s.step hp hc d
      have := first c hc
      have := (s.simple c hc).1.two_le
      omega
    have mem := inside p hp sup (le_trans (Nat.add_le_add_right (first q hq) 1) lq)
    have retained : p+1 ∈ discard j u (a*M/b-tail j u H) (decreasing l) := by
      apply discard_mem (sorted_decreasing l) ((mem_decreasing _ _).mpr mem)
      have lb := s.threshold out hu ((decreasing l).filter (fun n => p+1 ≤ n)) (by
        intro r hr sp le
        exact List.mem_filter.mpr ⟨(mem_decreasing _ _).mpr (inside r hr sp le),
          decide_eq_true (Nat.add_le_add_right (first r hr) 1)⟩)
      exact Nat.sub_le_iff_le_add'.mpr lb
    have branch := List.all_eq_true.mp branches (p+1) retained
    have next := s.remove hp first
    have miss : ∀ q ∈ P.erase p, q ∉ ({17,31,137,547} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 44 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 44 s out pass
private def e0 : Entry := (97928,352894647771068932072758430397924427211589665127290529907,18222327433375497369333350973308557155931803336220115376171123,0,[97927,8221,8191,6007,823,127,73])
private def e1 : Entry := (8192,430603817784122999092743829285749835075747881,1849097663857822870669070814267166676044206112809,0,[8191,6121,6007,4111,823,127,73])
private def e2 : Entry := (1048574,435827516171458355896284835388894095156759751433749729627750356916607,662196597253330934394054880462511286020527774185751823318809356462431574399,0,[1048573,131071,16381,13183,12241,9343,5503,751,191,127])
private def e3 : Entry := (13184,40499721074995405822485889691482252683415927316295,561012013799733550304127927406251387798359104100163399,0,[13183,12241,9343,8191,5503,751,191,127])
private def e4 : Entry := (97928,761805294207047654379943766983331337972265298723718507,43890654081077341900808026258698978484868447810771080037739,0,[97927,16381,6007,5503,191,127,103,73])
private def e5 : Entry := (391712,47749777848135801509488957266425373552843278881040851131039,18518927227628454393062933382880222138761074985468620274561833631,0,[391711,131071,13183,8191,6007,5503,191,127,73])
private def e6 : Entry := (524288,79911856685893626092464228767242121543890731828046042427519,24786724905329795355187334934454541803688504333313045888139980927,0,[524287,131071,13183,12241,8191,6007,5503,191,127,73])
private def e7 : Entry := (262112,845737516559076814155396831064334013864566647393157025,94542850437120325093312427272668565208802818016775249657761,0,[262111,13183,12241,6007,5503,191,127,73])
private def e8 : Entry := (131072,242593522490932179149885888100536658151154454403551105,47277016033832224249671143733212041884861734762282959310721,0,[131071,13183,12241,8191,6007,5503,191,127,73])
private def e9 : Entry := (16382,12356047023293288291166909927620634742202098972413,448197678690017481397449388408702181062101849446741757,0,[16381,12241,6007,5503,191,127,103,73])
private def e10 : Entry := (13184,4602747207479736225622031005523484094272071069823,360697759487851807414844959855437449053274444860289151,0,[13183,12241,8191,6007,5503,191,127,73])
private def e11 : Entry := (6008,20312815893014343294840915044082423,44581326768519932639241273363263398647,0,[6007,5503,3061,191,127,103,73])
private def e12 : Entry := (263072,2598853622079850169101543026382855071528325989,483131729241479633600477504073567646517207854158693,0,[263071,262111,131071,751,191,127,103,73])
private def e13 : Entry := (263072,1731694908436342658938581746681824330075185861,388817166625534366549231150702529005113403773133509,0,[263071,210943,131071,8191,751,191,127,73])
private def e14 : Entry := (263072,690453676294044710525269891130868092683047621,275568911326838361084319957161319379412775983534789,0,[263071,149503,131071,8191,751,191,127,103])
private def e15 : Entry := (388112,1516519151739721318122824809288798589230147221,406549280399476046994144177403958724691326294976149,0,[388111,149503,131071,8221,8191,751,103])
private def e16 : Entry := (263072,16947285679399380670789580982274678342971,1843233321918880297280455624043125418304488763,0,[263071,131071,8191,751,191,127,103,73])
private def e17 : Entry := (262112,16859873372324530712279061793022799702651,1836506985724308774439134317631238891847477883,0,[262111,131071,8221,751,191,127,103,73])
private def e18 : Entry := (149504,6606409752444630578995160893777435193115,1047507750101069145152145075516949338440101659,0,[149503,131071,8221,8191,751,191,127,103])
private def e19 : Entry := (210944,12200797405235027923668389005897668173595,1477993266553646606996708685877687031688797979,0,[210943,131071,8221,8191,751,191,127,73])
private def e20 : Entry := (240608,14901837693847891641643431953780718159483,1685837054965906662793537054004980699210434171,0,[240607,131071,8221,8191,751,191,127])
private def e21 : Entry := (131072,91054486536302040115124155470706917,7006600202678669626376360845715131726053,0,[131071,8221,8191,751,191,127,103,73])
private def e22 : Entry := (8222,1102531521958878759787336566555,53456525109892116687721622980790043,0,[8221,8191,751,191,127,103,73])
private def e23 : Entry := (258,472228177769207145,257129400061195523433,0,[257,191,127,103,73,47])
private def e24 : Entry := (192,5708262325398633,1000503502183640169,1,[191,127,103,73,47,43])
private def e25 : Entry := (24,7823,73359,3,[11,13,19])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b0 : excluded e0 := by
  apply exclude e0 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b1 : excluded e1 := by
  apply exclude e1 [e0]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b0, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b2 : excluded e2 := by
  apply exclude e2 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b3 : excluded e3 := by
  apply exclude e3 [e2]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b2, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b4 : excluded e4 := by
  apply exclude e4 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b5 : excluded e5 := by
  apply exclude e5 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b6 : excluded e6 := by
  apply exclude e6 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b7 : excluded e7 := by
  apply exclude e7 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b8 : excluded e8 := by
  apply exclude e8 [e5,e6]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b5, b6, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b9 : excluded e9 := by
  apply exclude e9 [e4]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b4, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b10 : excluded e10 := by
  apply exclude e10 [e7,e8]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b7, b8, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b11 : excluded e11 := by
  apply exclude e11 [e9,e10]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b9, b10, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b12 : excluded e12 := by
  apply exclude e12 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b13 : excluded e13 := by
  apply exclude e13 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b14 : excluded e14 := by
  apply exclude e14 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b15 : excluded e15 := by
  apply exclude e15 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b16 : excluded e16 := by
  apply exclude e16 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b17 : excluded e17 := by
  apply exclude e17 [e12]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b12, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b18 : excluded e18 := by
  apply exclude e18 [e14,e15]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b14, b15, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b19 : excluded e19 := by
  apply exclude e19 [e13]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b13, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b20 : excluded e20 := by
  apply exclude e20 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b21 : excluded e21 := by
  apply exclude e21 [e16,e17,e18,e19,e20]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b16, b17, b18, b19, b20, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b22 : excluded e22 := by
  apply exclude e22 [e21]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b21, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b23 : excluded e23 := by
  apply exclude e23 [e22]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b22, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b24 : excluded e24 := by
  apply exclude e24 [e3,e11,e23]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b3, b11, b23, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block : excluded e25 := by
  apply exclude e25 [e1,e24]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b1, b24, by simp⟩

private lemma residual {a : ℕ} {X : Finset ℕ}
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 24 ≤ p)
    (div : (∏ r ∈ X, (r+1)) ∣ 2^a*73359*(∏ r ∈ X,r))
    (lt : 65536*(∏ r ∈ X,(r+1)) < 73359*(∏ r ∈ X,r))
    (ge : (2^256*73359)*(∏ r ∈ X,r) ≤ ((2^256+1)*65536)*(∏ r ∈ X,(r+1))) :
    State 3 [11,13,19] 24 7823 73359 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      (if c = 3 then 3 else [11,13,19].count c) + if c ∈ X then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*73359 ≠ (0:ℕ) := by positivity
    have h := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr np)
      (mul_ne_zero nz (prod_ne_zero_iff.mpr pp))).mpr div c
    rw [Nat.factorization_prod np,Nat.factorization_mul nz (prod_ne_zero_iff.mpr pp),
      Nat.factorization_prod pp] at h
    have ep : (∑ p ∈ X, p.factorization c) = if c ∈ X then 1 else 0 := by
      calc
        _ = ∑ p ∈ X, if p = c then 1 else 0 := by
          refine sum_congr rfl fun p hp => ?_
          rw [(prime p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    have value : Nat.factorization (2^a*73359) c =
        if c = 3 then 3 else [11,13,19].count c := by
      rw [show (73359:ℕ) = 3^3*11*13*19 by decide,
        Nat.factorization_mul (by positivity) (by decide),Nat.factorization_pow,
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_pow,
        Nat.prime_two.factorization,Nat.prime_three.factorization,(by decide : Nat.Prime 11).factorization,
        (by decide : Nat.Prime 13).factorization,(by decide : Nat.Prime 19).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega,List.count_cons]
      split_ifs <;> omega
    simpa only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] using h
  have den : 0 < ∏ p ∈ X, (p:ℚ) := by
    exact prod_pos fun p hp => by exact_mod_cast (prime p hp).1.pos
  have mul : (∏ p ∈ X, A p)*(∏ p ∈ X, (p:ℚ)) = ∏ p ∈ X, ((p:ℚ)+1) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have pos := (prime p hp).1.pos
    unfold A
    field_simp
  constructor
  · decide
  · have miss : 3 ∉ X := fun h => (by have := (prime _ h).2; omega)
    simpa [miss] using ordinary 3 (by decide)
  · intro h mem
    simp at mem
    rcases mem with rfl|rfl|rfl <;> norm_num
  · intro p h
    obtain ⟨pr,gt⟩ := prime p h
    exact ⟨pr, by omega, by omega⟩
  · intro c _ gt
    simpa [show c ≠ 3 by omega] using ordinary c (by omega)
  · intro c hc mem
    have := (prime c mem).2
    simp at hc; omega
  · intro c hc
    rcases hc with mem|mem
    · have := (prime c mem).2
      omega
    · simp at mem; omega
  · decide
  · have h : (65536:ℚ)*(∏ r ∈ X, ((r:ℚ)+1)) < 73359*(∏ r ∈ X,(r:ℚ)) := by
      have c := (Nat.cast_lt (α := ℚ)).mpr lt
      push_cast at c
      exact c
    apply (mul_lt_mul_iff_left₀ den).mp
    rw [mul_assoc,mul]
    linarith only [h]
  · have h : ((2:ℚ)^256*73359)*(∏ r ∈ X,(r:ℚ)) ≤
        ((2^256+1)*65536)*(∏ r ∈ X,((r:ℚ)+1)) := by
      have c := (Nat.cast_le (α := ℚ)).mpr ge
      push_cast at c
      norm_num
      exact c
    apply (mul_le_mul_iff_left₀ den).mp
    rw [mul_assoc,mul]
    have hpos : 0 ≤ ∏ p ∈ X, ((p:ℚ)+1) := prod_nonneg fun p _ => by positivity
    norm_num [M]
    linarith only [h,hpos]

private def fixed : Finset ℕ := {5,7,11,13,19,23,137,547}

private lemma cutoff (p : ℕ) (prime : Nat.Prime p) (gt : 3 < p) (miss : p ∉ fixed)
    (ne : p ≠ 17) : 24 ≤ p := by
  by_contra! small
  have h : ∀ n : Fin 24, Nat.Prime n.val → 3 < n.val → n.val ∈ fixed ∨ n.val = 17 := by
    decide +kernel
  exact (h ⟨p,small⟩ prime gt).elim miss ne

end

end Gap547

open Gap547

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H3_R1.H2 := by
  intro P prime base div _ h11 h13 h17 h19 h31 lt
  by_contra! ge
  obtain ⟨a,ha⟩ := div
  have sub : fixed ⊆ P := by
    intro p hp
    simp [fixed] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | assumption | exact base (by decide)
  have key : 547 ∈ P := base (by decide)
  let X := P \ fixed
  have pp (p : ℕ) (hp : p ∈ X) : Nat.Prime p ∧ 24 ≤ p := by
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨pr,gt⟩ := prime _ mem
    exact ⟨pr,cutoff p pr gt miss (fun e => h17 (e ▸ mem))⟩
  have out : ∀ p ∈ X, p ∉ ({17,31,137,547} : Finset ℕ) := by
    intro p hp
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    simp [fixed] at miss
    simp only [mem_insert, mem_singleton]
    rintro (rfl|rfl|rfl|rfl) <;> tauto
  have hp : (∏ p ∈ P, p) = (∏ p ∈ X,p)*163905456715 := by
    rw [← prod_sdiff sub (f := fun p => p),show (∏ p ∈ fixed, p) = 163905456715 by decide]
  have hs : (∏ p ∈ P, (p+1)) = (∏ p ∈ X,(p+1))*292719329280 := by
    rw [← prod_sdiff sub (f := fun p => p+1),show (∏ p ∈ fixed, (p+1)) = 292719329280 by decide]
  have er : (∏ p ∈ P.erase 547, p) = (∏ p ∈ X,p)*299644345 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 547)
    rw [mul_prod_erase P (fun p => p) key,hp]
    ring
  rw [hs,er] at ha
  rw [hs,hp] at lt ge
  refine block X ?_ out
  apply residual (a := a) pp
  · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8933085)
    rw [show 8933085*(2^a*73359*(∏ r ∈ X,r)) = 2^a*3^7*((∏ r ∈ X,r)*299644345) by ring]
    exact dvd_trans ⟨32768,by ring⟩ ha
  · linarith only [lt]
  · linarith only [ge]
