import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-
# The branch without 103, 563, 1663 or 6007

We use the split of @PastaPastaPasta. The factor 19 of 37+1 forces 19
into the set. Removing the four specified primes leaves only
7, 37, 43 and 47 as possible factors greater than three outside the
remaining set. At most one further factor of three is available.

We use @adammcarter's path bound. A root p accounts for its entire path.
If every possible successor q has q+1 ≥ k*p, this path costs at most
(k+2)/(k*(p+1)) in reciprocal deficit. Each non-dyadic shift can use 2/u
against a divisor it consumes. Shifts above u use at most this allowance
or come from a geometric series of total cost at most 4/u. Sort the small
shifts and discard the high end until the accumulated cost could cover
the deficit. Six dyadic levels suffice per seed.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace FourPrimes

private def M : ℕ := 10^30
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private def screen (m p : ℕ) : Bool :=
  forceNat (Nat.gcd p m) fun d => d == 1 || d == p

private def keep (x : ℕ) : Bool := forceNat x fun p =>
  screen 15796600294037956844985091438003776785454710833130209692714649699201264972258586644950260173576675246748640065901213561299849163276439036837866835909333113485215742914915133284613259020962671395492860334236721309940270575538338769703502447851755 p &&
  cond (Nat.ble 16382 p) true (!([2,3,5,7,11,17,23,137,547,19,37,43,47,103,563,1663,6007].contains p)) &&
  screen 36153331072680033274756966172315968148923560638359270272299070761038851319164359022036146913751347841886540554245618459745708902954544418227609506964053416465134385269081115396538248152651582637489714971387128698843738294236263605145441870588692396977346124670737419025466869887129022446683362795641817748722625479909642516469312980764266261256975374920397363275810991766358459144256654865818251580633834657630944193895475060697801384324375482192541872168637428842508959607853859021472678104493314823561644873984059791457444115826299766104661695362914756738498906131544600653887449776179386205106456138502245528902071122631823204733264357803039720001419554379088328235701852643403816720665614070005507713520677148328598411946932824973890921474434155361712170835444814617318344404629566465642374009949245282090395228944238888272034672278588074676015404202622843046380687597184441817861501944920722031095021194055650649583621147625324903996720967631380659063402447619945606174809825640491457152260882475001925723765060860623943617201522436860595528355398071770228004881653943434896916814973464749875807247760942016529510207237052496235265185186770662892915055132703756241620733931097002117416165281694991713731199366515326779807437953584850525905527495149484312364796914443902238830722268757812847552337670766102679798993712609463604542784022984336804567755360319005021669031005333761663946587941847580585558746775680410037957167968503900436851156008770638867580504231674055792175476422539498306517069300785896119613484130223266005690920090330439976333584006264203316568928540315330042141912068506685267907903052186054728056326295023427989691795354540573094271795226052623644748697479447534588386549505356109000916805231909746151261361602980160653779113968639334808314117939102876307576155489801741865897464844957893130670436806197841511653742832172811192158361678185120595448195545893031017651212281251732579670503299279804525529219366312603847297434160219208724423007836666180153349497189701937964275958638727698711205575566589694115875280904169972600148004768519694175440169111201208897455263177617806824305502177365849353708737357638569695616904364695819048355805147085264523162134972026980436818560927734022989524733450490406954765761483706439133173257007918531807757380232223413595859252588489137250190388171770976457656467923491991304234978691980994640660270252449669806051171466201141269387927493360525167494243827936683227062695926198393333876982713790672286692593404455697169251968768707013731384744891564346147837844073270347913221577061599951944204319132631433495120658974908278440124986615557773970015082788409538672661636145889543204132492502757813182335842452952805308160130013753066251640448114501218900488395339600408287988416288224837717110094857608660011127410515566948385984061224187283144675481677680001611313008781409030487117315807801675770481489406105653026685202351342274901540517350686543954026705991825354841731943844153755063959932379651385998422861017110637050470040339394915296433396921524505150439836437949867346497192176868235200464619737988043824035110075733719681059862558266903345082729798950341462412182453333211676778577596418442619759708490298846416347555618740047434077947794170288462994413715593049015470736829989554900416197950304874729774548586337722605247908740605735669915476451256833272467406086782682220554875387809602008196349127274352552102007998935818279043628868188468434325627935658795378590787187362704741458320096154956632624007215146138251455262671865654207294007121729500559376976547792420262659215394473396739644179787104583773590646451035343297553407791558415365869545643334500618830958436610283016065573093099816454747917359372106964300662029096851759201740424219994526096181776286181034146482285430902024950093250257069106161078921874720167633596946022878731533043571785197414964781858631080852015885534267115416546013577378449322827207161330517987766570477091800342713096164060681677549617583780267281883414329968205795910033792033167348685566391766177752268664523972588817289105990107623446372523648462646164571827935106583730761711420754978158579835971563049709055672052722351041335286127536511321489447352013547048771189198133763170208802126701768032224830362085435289776111718855578387511807247706936733303587622806009261049812938294220382325381610927763306591146112796656644177469803896543115869114831344211607052875373007700934416544534733707067559900818075448231584868222562584540956104116190913796611433053135025372604801180124820512657739701497448796166416877004373723443317240111675402696168991499291645846236671195357701326576547107449858231741165712416945620521199686181362305003014067545203145189491063335627633403242159244490655737327829636357607589454550518038959705332610866650551079213818411371225257908811056265381778179402337224990254159785043203006767454264740641485540824122085506671697890968299517336054106979162968854252815760066505774310801549856954828282392046067732977943889895131494997778648650477958916615395591151292156632209392435970472809038073634614254974827030576181302717704709629796792987715079445449890859738143170306001817581084768160767210376479387682232021494561882837757421827352383662101755589830915586014362535826939830814842596037489216958897787000565787148315176958066186440316689133091794159532678508652807156406700438386705318551961789857176507242462485135617463573101151728523734789207054746090562344430689938222320263558564055256802014816014777067755550041729959312604913233520886936878472928264540153585754262985117454150270804668337773503601693771762846013990824987915880451995128009248894927835498523690470481661646576490665982161796147256982532042750201297452440028330901613399513684891140709200672336019608372672108758742633415565158811514050053265345592833993316942084567029481500664951368386324437913337062051388563013944234329736255181123647702226288016911178561622087419571474867914913461419098157082583237795446889286534391137610169492423124355697070956863159990673100333040283893271431389206166484813469840275950431400325838714200774888001659693847554421230758739778424711353462205852880763076530775555754157952317898965534230238242296581719882586718945862479831735983822925329895053415769824923929079848022314226730244291213485516557402235394901338187637440811294955608259616779867393884328634371996748044634544142788427683926658982626864613434386238052159607828258703982216112961984485104954142803462114967669254601677215101613677055126345229065009883954160830572841686890376722627049617088728688422880565664493731485151397483894145383786502126947073901881602758234845777995337997839940192766311609458927095456894070110595618905047574586253098338898553002737073548151143566547201069849653535730903430741989021680078822408217279574724794273145393684841892109820980249905965193434491829166873070310449100654993194355725858999750092969841555579175967488199257514039518354991212725808555965351203362069658226466971425964292650400681206409402394541860335178977478793482379568069331665358007182211342587059384117875383473041524585953486128945144708606441188556524917130314529365452421036572796791670236016305020271154167048878121619488205188139783141342796449589190592895918259083605833721757441118598503317558821272569488655274691578148790355455225362701900979984721756935652940088682072766121298427498904168434368911218334030206510670607978168971039797890820260977772480322722868652164129926058898548604057375821829046965063093248530340339499462741533453092423914163607482898991812095316534634489558607274699675311265337475305708276791396585781 p &&
  screen 382529849727738090869931604103822361515054347628535792351109273284813158499148950389712549287772916461011172189683837008484579536367107721933268406513124584060952308357591311490196067890651420235770694775096591274231378798754135357708561098602082428424123802555171801031520344464252132168616118578526485157209803122621610560596499881086003188687839061929343676714275627785046577341427017217579638305070950042824921429516812468843865853426546478584761862845 p &&
  screen 52554398589721638875657796455 p

private def mult (j p : ℕ) : ℕ :=
  cond (keep (2*p-1)) 2 <| cond (keep (4*p-1)) 4 <| cond (j == 0)
    (cond (keep (8*p-1)) 8 10) 6

private def fee (j u n : ℕ) : ℕ :=
  forceNat (mult j (n-1)) fun k =>
  (k+2)*M/(k*n)+1 - cond (n == 1 <<< n.log2) 0 (2*M/u)

private def layer (u n : ℕ) (r l : List ℕ) :=
  cond (Nat.ble n u) (cond (keep (n-1)) (n :: r) r) l

-- Once n is the first shift above lo, the cutoff is below 64*n.
-- When the base is coprime to three, only one exponent parity survives.
private def emit (lo u v : ℕ) (l : List ℕ) : List ℕ :=
  forceNat (v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v) + 1) 0)) fun n =>
  forceNat (n%3) fun r => cond (r == 0)
    (layer u n (layer u (2*n) (layer u (4*n) (layer u (8*n) (layer u (16*n) (layer u (32*n) l l) l) l) l) l) l)
    (cond (r == 1)
      (layer u (2*n) (layer u (8*n) (layer u (32*n) l l) l) l)
      (layer u n (layer u (4*n) (layer u (16*n) l l) l) l))

private def walk (j lo u : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], v, l => emit lo u v (cond (j == 0) l
      (emit lo u (3*v) (cond (j == 1) l
        (emit lo u (9*v) (cond (j == 2) l (emit lo u (27*v) l))))))
  | h :: H, v, l =>
    walk j lo u H v (cond (Nat.ble (h*v) u) (walk j lo u H (h*v) l) l)

private def roots (j lo u : ℕ) (H : List ℕ) := walk j lo u H 2 []

private def place (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => cond (Nat.ble y x) (x :: y :: ys) (y :: place x ys)

private def decreasing : List ℕ → List ℕ
  | [] => []
  | x :: xs => place x (decreasing xs)

private def discard (j u : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | g, n :: ns => forceNat (fee j u n) fun d =>
    cond (Nat.ble g d) (n :: ns) (discard j u (g-d) ns)

private def tail (j u : ℕ) (H : List ℕ) : ℕ := 2 + (2*(H.length+j) + 4)*M/u

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: H.filter (fun h => n % h != 0)

private def left (j n : ℕ) : ℕ :=
  if n % 27 = 0 then j-3 else if n % 9 = 0 then j-2 else if n % 3 = 0 then j-1 else j

private abbrev Entry := ℕ × ℕ × ℕ × ℕ × List ℕ

private def scan (cuts : List Entry) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, H, j, lo, a, b =>
    forceNat a fun a => forceNat b fun b =>
    forceNat (62*b/a) fun u => forceNat (max lo (b/a)) fun x =>
    let l := roots j x u H
    forceNat (a*M/b) fun g => forceNat (tail j u H) fun t =>
    (Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (t+1) g) &&
      (discard j u (g-t) (decreasing l)).all fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1)))

private lemma forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private lemma mem_place (x y : ℕ) (l : List ℕ) : y ∈ place x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [place]
  | cons n l ih =>
    rw [place]
    cases Nat.ble n x <;> simp [ih]
    tauto

private lemma mem_decreasing (y : ℕ) (l : List ℕ) : y ∈ decreasing l ↔ y ∈ l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [decreasing,mem_place,ih]

private lemma place_sorted (x : ℕ) {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (place x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [place]
  | cons y l ih =>
    rw [place]
    obtain ⟨ge,sorted⟩ := List.pairwise_cons.mp h
    by_cases le : y ≤ x
    · rw [Nat.ble_eq.mpr le,cond_true]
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
    rw [discard,forceNat_eq]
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
  simpa [screen,forceNat_eq] using hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m)

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({2,3,5,7,11,17,23,137,547,19,37,43,47,103,563,1663,6007} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([2,3,5,7,11,17,23,137,547,19,37,43,47,103,563,1663,6007] : List ℕ).contains p = false := by simpa using out
  simp only [keep,forceNat_eq,screen_ok _ hp,no]
  simp

private lemma mem_layer {u n x : ℕ} {r l : List ℕ} :
    x ∈ layer u n r l ↔ (n ≤ u ∧ ((x = n ∧ keep (x-1) = true) ∨ x ∈ r)) ∨
      (¬n ≤ u ∧ x ∈ l) := by
  by_cases le : n ≤ u
  · simp only [layer,Nat.ble_eq.mpr le,cond_true,le,not_true_eq_false,false_and,or_false,true_and]
    by_cases eq : x = n
    · subst n; cases keep (x-1) <;> simp
    · cases keep (n-1) <;> simp [eq]
  · simp [layer,Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),le]

private lemma layer_old {x : ℕ} {r l : List ℕ} {u n : ℕ} (h : x ∈ l) (a : x ∈ r) :
    x ∈ layer u n r l := by
  rw [mem_layer]
  by_cases le : n ≤ u
  · exact Or.inl ⟨le,Or.inr a⟩
  · exact Or.inr ⟨le,h⟩

private lemma emit_old {x : ℕ} {l : List ℕ} (h : x ∈ l) (lo u v : ℕ) : x ∈ emit lo u v l := by
  simp only [emit,forceNat_eq,cond_eq_ite]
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
  rw [emit,forceNat_eq,forceNat_eq]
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
    rw [walk]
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
    rw [walk]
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
    rw [walk]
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
    rw [walk]
    by_cases d : h ∣ v
    · obtain ⟨w,rfl⟩ := d
      have e : x = 2^i * (h*b*w) := by rw [rep]; ring
      have hi : h*b ≤ u := le_trans (Nat.le_of_dvd (by omega : 0 < x)
        (show h*b ∣ x by rw [e]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)) le
      rw [Nat.ble_eq.mpr hi,cond_true]
      exact walk_old (ih tg l e (Nat.dvd_of_mul_dvd_mul_left ph.pos dv')) _ _ _ _ _
    · exact ih tg _ rep ((ph.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv')

private def Supported (j : ℕ) (H : List ℕ) (n : ℕ) : Prop :=
  n.factorization 3 ≤ j ∧
  ∀ c : ℕ, c.Prime → c ∣ n → c = 2 ∨ c = 3 ∨ (c ∈ H ∧ ¬c^2 ∣ n)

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
    rcases supp.2 p hp (dvd_trans pi dv) with rfl | rfl | ⟨mem,ns⟩
    · exact (odd.not_two_dvd_nat pi).elim
    · have small := ((hp.pow_dvd_iff_le_factorization hn.ne').mp (dvd_trans hi dv)).trans supp.1
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ small) _
    · have small : i = 1 := by
        by_contra bad
        exact ns (dvd_trans (pow_dvd_pow p (by omega : 2 ≤ i)) (dvd_trans hi dv))
      rw [small,pow_one]
      exact dvd_mul_of_dvd_right (List.dvd_prod mem) _
  refine ⟨v,seed,?_⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at eq; exact (odd.not_two_dvd_nat (eq ▸ even)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ,mul_assoc]⟩

private lemma root_mem {lo u j p : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({2,3,5,7,11,17,23,137,547,19,37,43,47,103,563,1663,6007} : Finset ℕ))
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
  support : ∀ p ∈ P, ∀ c : ℕ, Nat.Prime c → c ∣ p+1 →
    c = 2 ∨ c = 3 ∨ ((c ∈ P ∨ c ∈ H) ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c : ℕ, (c ∈ P ∨ c ∈ H) → c ∣ p+1 → c ∣ q+1 → p = q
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
    simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at hh
    rcases hh with rfl|⟨mem,_⟩
    · exact (s.simple _ hp).1
    · exact s.good _ mem
  · intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,n2,_⟩ := s.simple q mem
    exact ⟨pr,n2,by have := first q mem; omega⟩
  · intro q hq c pc d
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    rcases s.support q mem c pc d with h|h|⟨hc,ns⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨?_,ns⟩)
    by_cases e : c = p
    · exact Or.inr (by simp [nextH,e])
    rcases hc with h|h
    · exact Or.inl (mem_erase.mpr ⟨e,h⟩)
    · have notdv : ¬ c ∣ p+1 := fun dv => ne (s.unique _ mem _ hp c (Or.inr h) d dv)
      exact Or.inr (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,by simpa [Nat.dvd_iff_mod_eq_zero] using notdv⟩))
  · intro q hq r hr c hc
    refine s.unique _ (mem_of_mem_erase hq) _ (mem_of_mem_erase hr) c ?_
    rcases hc with h|h
    · exact Or.inl (mem_of_mem_erase h)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at h
      rcases h with rfl|⟨h,_⟩
      · exact Or.inl hp
      · exact Or.inr h
  · intro h hh
    apply s.high
    rcases hh with x | y
    · exact Or.inl (mem_of_mem_erase x)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at y
      rcases y with rfl | ⟨mem,_⟩
      · exact Or.inl hp
      · exact Or.inr mem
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
  intro c pc d
  rcases s.support p hp c pc d with h|h|⟨h,ns⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h.resolve_left (fun e => none c e d),ns⟩)

private lemma mult_ge (j p : ℕ) : 2 ≤ mult j p := by
  simp only [mult,cond_eq_ite]
  split_ifs <;> decide

private lemma State.successor (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (out : p ∉ ({2,3,5,7,11,17,23,137,547,19,37,43,47,103,563,1663,6007} : Finset ℕ))
    (d : c ∣ p+1) : mult j c * c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  obtain ⟨v,eq⟩ := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  rw [eq,mul_right_comm]
  apply Nat.mul_le_mul_right
  have live : keep (2*v*c-1) = true := by
    rw [mul_right_comm,← eq,Nat.add_sub_cancel]
    exact keep_ok (s.simple p hp).1 out
  have pos : 0 < v := by by_contra! h; rw [show v = 0 by omega,mul_zero] at eq; omega
  have rule : j = 0 → v < 5 → v = 1 ∨ v = 2 ∨ v = 4 := by
    intro z small
    have miss (t : ℕ) (pr : t.Prime) (lt : 2 < t) (le : t ≤ 3) : ¬t ∣ v := by
      intro dv
      have dp : t ∣ p+1 := eq.symm ▸ dvd_mul_of_dvd_right dv _
      rcases s.support p hp t pr dp with rfl | rfl | ⟨h,_⟩
      · omega
      · have := (single_le_sum (f := fun x : ℕ => (x+1).factorization 3)
          (fun _ _ => Nat.zero_le _) hp).trans s.ternary
        have := pr.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
        omega
      · have := s.high t h; omega
    have h3 := miss 3 (by decide) (by decide) (by decide)
    omega
  by_cases h : v = 1 ∨ v = 2 ∨ v = 4
  · rcases h with rfl|rfl|rfl <;> norm_num at live <;>
      simp only [mult,cond_eq_ite,live] <;> split_ifs <;> omega
  · simp only [mult,cond_eq_ite,beq_iff_eq]
    split_ifs <;> omega

private def loss (j n : ℕ) : ℚ :=
  let k : ℚ := mult j (n-1)
  (k+2)/(k*n)

private def weight (j p : ℕ) : ℚ := (1 - loss j (p+1))⁻¹

private lemma le_W (j n : ℕ) (hn : 0 < n) : loss j n ≤ W n := by
  have big : (2 : ℚ) ≤ mult j (n-1) := by exact_mod_cast mult_ge _ _
  have kp : (0 : ℚ) < mult j (n-1) := by linarith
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
  have kp : (0 : ℚ) < mult j p := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  simp only [loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  apply sub_le_sub_left
  field_simp
  linarith

private lemma weight_step {p c : ℕ} (hp : 2 ≤ p) (hc : 2 ≤ c) (step : mult j c * c ≤ p+1) :
    A c * weight j p ≤ weight j c := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hc' : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have kp : (0 : ℚ) < mult j c := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  rw [weight,weight,← div_eq_mul_inv,div_le_iff₀ (weight_pos j p hp),inv_mul_eq_div,
    le_div_iff₀ (weight_pos j c hc)]
  have eq : A c * (1 - loss j (c+1)) = 1 - 2 / ((mult j c : ℚ) * c) := by
    simp only [A,loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [eq]
  refine sub_le_sub_left ((le_W j (p+1) (by omega)).trans ?_) _
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast step)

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
    have nn : 0 ≤ ∑ q ∈ Q, loss j (q+1) := sum_nonneg (fun _ _ => by unfold loss; dsimp only; positivity)
    have pn : 0 ≤ loss j (p+1) := by unfold loss; dsimp only; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    nlinarith [mul_nonneg pn nn]

private lemma State.total_loss (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,19,37,43,47,103,563,1663,6007} : Finset ℕ)) :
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
    refine path_bound f (weight j) P.card P rfl (fun p hp => (s.simple p hp).1.pos) ?_ ?_
      (fun p hp => le_weight j p (high p hp)) ?_
    · intro p hp h
      have := s.step hp h ((hf p).1 h)
      have := high (f p) h
      omega
    · intro p hp q hq h e
      apply s.unique _ hp _ hq (f p) (Or.inl h) ((hf p).1 h)
      rw [e] at h ⊢
      exact (hf q).1 h
    · intro p hp h
      exact weight_step (high p hp) (high _ h) (s.successor hp h (out p hp) ((hf p).1 h))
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

private lemma credit_sum (s : State j H lo a b P) {T : Finset ℕ}
    (prop : ∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) {u : ℕ} (hu : 0 < u) :
    ∑ n ∈ T, debit u n ≤ (2*((H.length : ℚ)+j) + 4) / (u : ℚ) := by
  classical
  let X := T.filter fun n => n ≠ 1 <<< n.log2
  let F := X.filter fun n => ∃ h ∈ H, h ∣ n
  let G := X.filter fun n => ¬∃ h ∈ H, h ∣ n
  have sub : X ⊆ T := filter_subset _ _
  have first : F.card ≤ H.length := by
    have ok : ∀ n ∈ F, ∃ h ∈ H, h ∣ n := fun _ hn => (mem_filter.mp hn).2
    choose! f mem dv using ok
    refine le_trans (card_le_card_of_injOn f (t := H.toFinset) ?_ ?_) (List.toFinset_card_le _)
    · exact fun x hx => List.mem_toFinset.mpr (mem _ hx)
    · intro x hx y hy e
      obtain ⟨p,hp,px,_⟩ := prop x (sub (mem_filter.mp hx).1)
      obtain ⟨q,hq,qy,_⟩ := prop y (sub (mem_filter.mp hy).1)
      subst x y
      exact congrArg (· + 1) (s.unique p hp q hq (f _) (Or.inr (mem _ hx)) (dv _ hx) (e.symm ▸ dv _ hy))
  have second : G.card ≤ j := by
    have div : ∀ n ∈ G, 3 ∣ n := by
      intro n hn
      obtain ⟨mem,no⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n (sub mem)
      by_contra fail
      have pure : Supported 0 [] (p+1) := by
        refine ⟨by rw [Nat.factorization_eq_zero_of_not_dvd fail],?_⟩
        intro c pc d
        rcases supp.2 c pc d with h | rfl | ⟨h,_⟩
        · exact Or.inl h
        · exact (fail d).elim
        · exact (no ⟨c,h,d⟩).elim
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
  rw [← sum_filter_add_sum_filter_not T (fun n => n ≠ 1 <<< n.log2),add_div]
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
           apply dyad_sum (v := 1) hu _ (fun n hn => (mem_filter.mp hn).2.le)
           intro n hn
           refine ⟨n.log2,?_⟩
           simpa [Nat.shiftLeft_eq] using (mem_filter.mp (mem_filter.mp hn).1).2

private lemma short_bound (j : ℕ) {u n : ℕ} (hu : 0 < u) (hn : 0 < n) (le : n ≤ u) :
    (loss j n - debit u n) * (M : ℚ) ≤ fee j u n := by
  let k := mult j (n-1)
  have kp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  have raw : loss j n * (M : ℚ) ≤ (↑((k+2)*M/(k*n)+1) : ℚ) := by
    refine le_trans (le_of_eq ?_) (roundup (n := (k+2)*M) (mul_pos kp hn))
    simp only [loss,k,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [sub_mul]
  by_cases e : n = 1 <<< n.log2
  · simpa only [fee,forceNat_eq,k,debit,if_pos e,if_neg (not_lt.mpr le),beq_iff_eq.mpr e,cond_true,
      Nat.sub_zero,zero_mul,sub_zero] using raw
  · have a : (↑(2*M/u) : ℚ) ≤ 2/(u : ℚ) * M := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2*M) u
    simp only [fee,forceNat_eq,debit,if_neg e,beq_eq_false_iff_ne.mpr e,cond_false]
    refine le_trans (sub_le_sub raw a) (sub_le_iff_le_add.mpr ?_)
    exact_mod_cast (show (k+2)*M/(k*n)+1 ≤ (k+2)*M/(k*n)+1 - 2*M/u + 2*M/u by omega)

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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,19,37,43,47,103,563,1663,6007} : Finset ℕ))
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
  have tf : ((2*((H.length : ℚ)+j) + 4) / u) * M + 1 ≤ (tail j u H : ℚ) := by
    have h := roundup (n := (2*(H.length+j)+4)*M) hu
    unfold tail
    push_cast at h ⊢
    rw [div_mul_eq_mul_div]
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
    (∀ p ∈ X, p ∉ ({2,3,5,7,11,17,23,137,547,19,37,43,47,103,563,1663,6007} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,19,37,43,47,103,563,1663,6007} : Finset ℕ))
    (pass : scan cuts k H j lo a b = true) : False := by
  induction k generalizing H j lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 62*b/a
    let l := roots j (max lo (b/a)) u H
    rw [scan,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq] at pass
    change ((Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (tail j u H+1) (a*M/b)) &&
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
    have miss : ∀ q ∈ P.erase p, q ∉ ({2,3,5,7,11,17,23,137,547,19,37,43,47,103,563,1663,6007} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 38 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 38 s out pass
private def e0 : Entry := (25448,367924530056046118446234795107151,11649990051472638322054011440157287247,0,[25447,8191,7927,6091,13,47])
private def e1 : Entry := (1118,149182865086801,266897300833311057,1,[1117,991,127,37,47])
private def e2 : Entry := (1524,290129522790975,363907420921336383,0,[1523,991,13,37,43,47])
private def e3 : Entry := (524288,1108632887909010259537094962707,284325688758274888636986692320816659,0,[524287,56767,8191,5503,991,127,13,47])
private def e4 : Entry := (992,69336236338131,211940828862262227,0,[991,887,127,13,43,47])
private def e5 : Entry := (633152,16461298947661463685219272762010331018852983,8904207098674564336881774114737379470576475601527,0,[633151,524287,524221,131071,991,37,43,47])
private def e6 : Entry := (340904,75175892989382705406938754573045,17443566074527309388609610410885636853,0,[340903,262111,131071,761,13,37,47])
private def e7 : Entry := (524222,143116543642341172759122215343927,26823711293695803953049162310700930871,0,[524221,131071,991,761,13,37,43,47])
private def e8 : Entry := (262112,370616364202961342324176899,51168708032863628036742447003651,0,[262111,131071,991,761,13,37,43,47])
private def e9 : Entry := (131072,2158749198069017214045,195217705601304897683586141,0,[131071,8191,991,761,13,37,43,47])
private def e10 : Entry := (2031104,19711558538077813378457866599225014543329515275652858282249,41566912407324368195495803731591270747965680290346460702541775113,0,[2031103,1048573,131071,26407,16381,6143,5503,751,37])
private def e11 : Entry := (24572,1123951697901630920258414835355635,16132616200070181359445284935120408563,0,[24571,8191,5503,3967,3301,751,37])
private def e12 : Entry := (8192,72461464730562145093037274729,656571413457742108967697079285353,0,[8191,6143,5503,3967,3301,751,37])
private def e13 : Entry := (7934,27859626595495156273392581,103514689326917519431944645573,1,[7933,5503,3301,751,37])
private def e14 : Entry := (5504,5156068179984249138793,13048618344499876393791081,1,[5503,3967,3301,751,37])
private def e15 : Entry := (6362,21919959199384484214493545,89287172797151016944491581801,0,[6361,6143,3967,751,127,13])
private def e16 : Entry := (524288,34511251848836311721170221056297723426580958157545569,14811357147370891753190865159690691158067823697388920971361,0,[524287,253951,131071,52813,8191,6361,6143,751])
private def e17 : Entry := (262112,127129467580475179606198094692201596994699588479,29158225142746297597949026483893008035509966406873983,0,[262111,131071,52813,6361,6143,751,31])
private def e18 : Entry := (16382,115267411150130320112165294905017,9968957206642841834202401870362121913,0,[16381,6361,6143,3301,751,31])
private def e19 : Entry := (16382,80439442187505453425443125601,1012059442756732338119879194753377,1,[16381,3967,3301,3181,751])
private def e20 : Entry := (262112,51124143182827197373796938078516179073,16838171380025916541081860500010804283994241,1,[262111,131071,7933,3301,3181,751])
private def e21 : Entry := (8192,8681599385150873733136949,61782518940036160070806372917,1,[8191,3967,3301,3181,751])
private def e22 : Entry := (6144,4109281327446039945291,11680111802871865621045323,0,[6143,3301,3181,751,31])
private def e23 : Entry := (3968,1980509219100025806283,7542732137716537671933387,1,[3967,3301,3181,751])
private def e24 : Entry := (3968,1291790794996663535,2284983985978957186287,1,[3967,3181,751,127,13])
private def e25 : Entry := (16382,511314628517786225557555635426285,24277297947087398902070024651062776813,0,[16381,15391,7933,2063,751,127])
private def e26 : Entry := (3968,585534759896164197,1481899391095438124901,0,[3967,2063,751,127,13,37])
private def e27 : Entry := (15392,26313864291030678642847749,211762745079170596336127930373,0,[15391,8191,6091,751,31,43])
private def e28 : Entry := (524288,17057430788436800962165137955812645,10080945092666285237985314449945366820133,0,[524287,253951,8191,6091,5503,751,13,37])
private def e29 : Entry := (194912,35516196901668904434630170043,14757696764272145359229295289210299,0,[194911,8191,5503,751,31,13,37])
private def e30 : Entry := (262112,73865503343436097944986781243,19845748349657722202712775664535099,0,[262111,6091,5503,751,31,13,37])
private def e31 : Entry := (15392,9196579013693012707878021,142269611301510901188830667909,0,[15391,6091,5503,751,31])
private def e32 : Entry := (5504,445771536630011697,1517597866331902826289,0,[5503,1523,751,31,13,37])
private def e33 : Entry := (2405792,888060158538776307379225492879746558079197956830849,3512502065981159787021561247115615876581049240235390039681,1,[2405791,571903,253951,131071,16381,751])
private def e34 : Entry := (8126432,6761560560192079152222124939348569677599303931507896293791,45620679213568838727427334514044567538098048708032298198571751839,1,[8126431,4194271,524287,75181,16381,1117,751])
private def e35 : Entry := (4194272,1522860790007175127875983219539965911278228402019905,5613864095267509036553357127384034582721252257975524335169,1,[4194271,524287,253951,75181,16381,1117,751])
private def e36 : Entry := (6152192,2858548428546859224820731855309194753781529419315745,8234461760369778606843056812227419521415388669508169366049,1,[6152191,524287,253951,131071,75181,16381,1117])
private def e37 : Entry := (571904,976011134940923083360335106392494153464291295,1460019621813016919184401823398464736371966326349791,1,[571903,253951,131071,75181,16381,751])
private def e38 : Entry := (524288,682197249397158258225437523376455035192092127,1338460031616342634167739072507244902086978227676639,1,[524287,253951,131071,75181,16381,1117,751])
private def e39 : Entry := (524288,23440420597197670075465721122634112678433,5270544442102384452779233287158723147721325089,1,[524287,131071,75181,16381,1117,751,31])
private def e40 : Entry := (253952,6170486507555544882705342385249477450273,2552914780676123257238381025101222998256638497,1,[253951,131071,75181,16381,1117,751])
private def e41 : Entry := (131072,63883219732636885922557035457299935,10052784909987057571099861883202755642847,1,[131071,75181,16381,1117,751,31])
private def e42 : Entry := (63488,747038115948875482813100239675,64767403250246818166135853204417339,1,[63487,37591,16381,1117,751])
private def e43 : Entry := (253952,18117296107954527410476277,3953543707097772543140097578229,1,[253951,9397,8191,1117,751])
private def e44 : Entry := (16382,1462382945281849746883,27138622531620983286588867,1,[16381,1117,751,127,31,37])
private def e45 : Entry := (9398,132644878224593537803,15568136006937450701671179,1,[9397,8191,1117,751,31])
private def e46 : Entry := (8192,190397775924578495,1656713419914595158207,1,[8191,1117,751,127,31,37])
private def e47 : Entry := (524288,248704015638388878721640857199217045,1003141946403299953039627872965304180836757,0,[524287,253951,131071,37591,8191,1031,751,13])
private def e48 : Entry := (262112,4498379754412175290627194414027,1974825023279665384491778361189786571,0,[262111,131071,37591,1031,751,31,13])
private def e49 : Entry := (65984,2539474988304211491891,100898553406801879163845683,0,[65983,8191,751,127,31,13,37])
private def e50 : Entry := (37592,788797855828521522795,57482647365459124920784491,0,[37591,8191,1031,751,31,13])
private def e51 : Entry := (131072,1344281302485823603044854346727,685950516567159440693708479703888871,1,[131071,61561,991,751,127,43])
private def e52 : Entry := (6152192,919181406695157984649694549,9480782051938258174876610032454997,1,[6152191,1048447,991,127,13,37,43])
private def e53 : Entry := (1048448,399893724468819415723,1541041565832117074206020267,1,[1048447,991,751,127,13,37,43])
private def e54 : Entry := (1173344,622624214999988961291,1724617776557283052171558923,1,[1173343,8191,751,127,13,43])
private def e55 : Entry := (15392,161065886371322933,2761835348434416606261,1,[15391,991,751,127,43])
private def e56 : Entry := (8192,1783327652856533,1469832586513306895061,1,[8191,991,751,127,13,37,43])
private def e57 : Entry := (9012,19923841284681873,1616977345509877723281,0,[9011,991,127,13,37,43])
private def e58 : Entry := (888,819658327971,160613080197334947,0,[887,751,127,31,13,43])
private def e59 : Entry := (992,22122577599787,179444828044598571,1,[991,751,127,13,37,43])
private def e60 : Entry := (2294,288818740021945,415203825132456633,1,[2293,751,127,13,43])
private def e61 : Entry := (1118,47931883640641,202260214859552577,1,[1117,751,127,31,37])
private def e62 : Entry := (3968,631713805993291,718322535673988427,1,[3967,751,127,13,37,43])
private def e63 : Entry := (1524,131095203105615,275776461263293263,0,[1523,751,31,13,37,43])
private def e64 : Entry := (2064,241706514709275,373556690470239003,0,[2063,751,127,31,13,37])
private def e65 : Entry := (3848,607133514525811,696593595850222707,1,[3847,751,127,31,43])
private def e66 : Entry := (3302,495293188348777,597726919652088681,1,[3301,751,31,37,43])
private def e67 : Entry := (1032,30316008088947,186687807985853811,0,[1031,751,127,31,13,37])
private def e68 : Entry := (524222,1101628847846167608978251207142375381,350893080715268235061842353718798897479637,0,[524221,131071,11887,1117,127,37,47])
private def e69 : Entry := (380384,6055021739083375488575132710905,971395845683375822362028803948853241,0,[380383,131071,8191,1117,127,37,47])
private def e70 : Entry := (1118,44556850925769,200105645327093961,0,[1117,743,127,37,47])
private def e71 : Entry := (131072,109750325127266073633921239173269,11703305044800681436497267016101087381,0,[131071,63487,56701,8191,127,13,43,47])
private def e72 : Entry := (92144,18182685749238674774565,1320567985744463010821069349,0,[92143,16381,127,31,43,47])
private def e73 : Entry := (28352,1249968055190788857,24804266469444403567353,0,[28351,8191,127,31,13,43,47])
private def e74 : Entry := (16382,352865179623582507,14331723361996711750443,0,[16381,443,127,31,13,43,47])
private def e75 : Entry := (5504,15306531079623,587787834461062599,0,[5503,443,127,31,13,47])
private def e76 : Entry := (744,200091645789,179145609066333,0,[743,127,13,37,43,47])
private def e77 : Entry := (992,347159255429,238941182482821,1,[991,127,13,37,43,47])
private def e78 : Entry := (888,285485741709,213865619437197,0,[887,127,31,13,43,47])
private def e79 : Entry := (752,204835762229,181074498531381,1,[751,127,31,13,37,43])
private def e80 : Entry := (762,210765907779,183485610362691,0,[761,31,13,37,43,47])
private def e81 : Entry := (4,516647,4710951,1,[7,37,43,47])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b0 : excluded e0 := by
  apply exclude e0 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b1 : excluded e1 := by
  apply exclude e1 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b2 : excluded e2 := by
  apply exclude e2 [e0]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b0, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b3 : excluded e3 := by
  apply exclude e3 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b4 : excluded e4 := by
  apply exclude e4 [e3]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b3, by simp⟩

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
  apply exclude e7 [e5]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b5, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b8 : excluded e8 := by
  apply exclude e8 [e6,e7]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b6, b7, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b9 : excluded e9 := by
  apply exclude e9 [e8]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b8, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b10 : excluded e10 := by
  apply exclude e10 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b11 : excluded e11 := by
  apply exclude e11 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b12 : excluded e12 := by
  apply exclude e12 [e10,e11]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b10, b11, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b13 : excluded e13 := by
  apply exclude e13 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b14 : excluded e14 := by
  apply exclude e14 [e12,e13]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b12, b13, by simp⟩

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
  apply exclude e17 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b18 : excluded e18 := by
  apply exclude e18 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b19 : excluded e19 := by
  apply exclude e19 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b20 : excluded e20 := by
  apply exclude e20 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b21 : excluded e21 := by
  apply exclude e21 [e19]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b19, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b22 : excluded e22 := by
  apply exclude e22 [e16,e17,e18]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b16, b17, b18, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b23 : excluded e23 := by
  apply exclude e23 [e20,e21]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b20, b21, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b24 : excluded e24 := by
  apply exclude e24 [e15]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b15, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b25 : excluded e25 := by
  apply exclude e25 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b26 : excluded e26 := by
  apply exclude e26 [e25]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b25, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b27 : excluded e27 := by
  apply exclude e27 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b28 : excluded e28 := by
  apply exclude e28 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b29 : excluded e29 := by
  apply exclude e29 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b30 : excluded e30 := by
  apply exclude e30 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b31 : excluded e31 := by
  apply exclude e31 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b32 : excluded e32 := by
  apply exclude e32 [e28,e29,e30,e31]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b28, b29, b30, b31, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b33 : excluded e33 := by
  apply exclude e33 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b34 : excluded e34 := by
  apply exclude e34 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b35 : excluded e35 := by
  apply exclude e35 [e34]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b34, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b36 : excluded e36 := by
  apply exclude e36 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b37 : excluded e37 := by
  apply exclude e37 [e33]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b33, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b38 : excluded e38 := by
  apply exclude e38 [e35,e36]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b35, b36, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b39 : excluded e39 := by
  apply exclude e39 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b40 : excluded e40 := by
  apply exclude e40 [e37,e38]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b37, b38, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b41 : excluded e41 := by
  apply exclude e41 [e39,e40]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b39, b40, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b42 : excluded e42 := by
  apply exclude e42 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b43 : excluded e43 := by
  apply exclude e43 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b44 : excluded e44 := by
  apply exclude e44 [e41,e42]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b41, b42, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b45 : excluded e45 := by
  apply exclude e45 [e43]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b43, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b46 : excluded e46 := by
  apply exclude e46 [e44,e45]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b44, b45, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b47 : excluded e47 := by
  apply exclude e47 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b48 : excluded e48 := by
  apply exclude e48 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b49 : excluded e49 := by
  apply exclude e49 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b50 : excluded e50 := by
  apply exclude e50 [e47,e48]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b47, b48, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b51 : excluded e51 := by
  apply exclude e51 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b52 : excluded e52 := by
  apply exclude e52 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b53 : excluded e53 := by
  apply exclude e53 [e52]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b52, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b54 : excluded e54 := by
  apply exclude e54 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b55 : excluded e55 := by
  apply exclude e55 [e51]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b51, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b56 : excluded e56 := by
  apply exclude e56 [e53,e54]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b53, b54, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b57 : excluded e57 := by
  apply exclude e57 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b58 : excluded e58 := by
  apply exclude e58 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b59 : excluded e59 := by
  apply exclude e59 [e55,e56,e57]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b55, b56, b57, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b60 : excluded e60 := by
  apply exclude e60 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b61 : excluded e61 := by
  apply exclude e61 [e46]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b46, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b62 : excluded e62 := by
  apply exclude e62 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b63 : excluded e63 := by
  apply exclude e63 [e27,e32]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b27, b32, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b64 : excluded e64 := by
  apply exclude e64 [e26]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b26, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b65 : excluded e65 := by
  apply exclude e65 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b66 : excluded e66 := by
  apply exclude e66 [e14]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b14, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b67 : excluded e67 := by
  apply exclude e67 [e49,e50]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b49, b50, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b68 : excluded e68 := by
  apply exclude e68 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b69 : excluded e69 := by
  apply exclude e69 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b70 : excluded e70 := by
  apply exclude e70 [e68,e69]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b68, b69, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b71 : excluded e71 := by
  apply exclude e71 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b72 : excluded e72 := by
  apply exclude e72 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b73 : excluded e73 := by
  apply exclude e73 [e71]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b71, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b74 : excluded e74 := by
  apply exclude e74 [e72]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b72, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b75 : excluded e75 := by
  apply exclude e75 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b76 : excluded e76 := by
  apply exclude e76 [e70]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b70, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b77 : excluded e77 := by
  apply exclude e77 [e1,e2]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b1, b2, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b78 : excluded e78 := by
  apply exclude e78 [e4]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b4, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b79 : excluded e79 := by
  apply exclude e79 [e22,e23,e24,e58,e59,e60,e61,e62,e63,e64,e65,e66,e67]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b22, b23, b24, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b80 : excluded e80 := by
  apply exclude e80 [e9]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b9, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block : excluded e81 := by
  apply exclude e81 [e73,e74,e75,e76,e77,e78,e79,e80]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b73, b74, b75, b76, b77, b78, b79, b80, by simp⟩

private def baseSet : Finset ℕ := {19,37,43,47}

private lemma residual {X : Finset ℕ} {a : ℕ}
    (large : 262 ≤ a)
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 4 ≤ p ∧ p ∉ insert 7 baseSet)
    (odd : Odd a)
    (balance : (2^a + 1)*4194304*(∏ p ∈ X, (p+1)) = 2^a*4710951*(∏ p ∈ X, p)) :
    State 1 [7,37,43,47] 4 516647 4710951 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 1 else if c ∈ X ∨ c ∈ [7,37,43,47] then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*1570317 ≠ (0:ℕ) := by positivity
    have div : (∏ q ∈ X, (q+1)) ∣ 2^a*1570317*(∏ q ∈ X,q) := by
      have d3 : 3 ∣ 2^a + 1 := by
        obtain ⟨k, rfl⟩ := odd
        apply Nat.dvd_of_mod_eq_zero
        rw [pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
        norm_num
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      rw [show 3 * (2^a*1570317*(∏ q ∈ X,q)) = 2^a*4710951*(∏ q ∈ X,q) by ring, ← balance]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left d3 _) dvd_rfl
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
    have value : Nat.factorization (2^a*1570317) c = if c = 3 then 1 else if c ∈ [7,37,43,47] then 1 else 0 := by
      rw [show (1570317:ℕ) = 7*37*43*47*3 by decide,Nat.factorization_mul (by positivity) (by decide),
        Nat.factorization_pow,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.prime_two.factorization,
        (by norm_num : Nat.Prime 7).factorization,(by norm_num : Nat.Prime 37).factorization,
        (by norm_num : Nat.Prime 43).factorization,(by norm_num : Nat.Prime 47).factorization,
        (by norm_num : Nat.Prime 3).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega]
      split_ifs <;> omega
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] at h
    by_cases mem : c ∈ X
    · have ge := (prime c mem).2.1
      have miss : c ∉ [7,37,43,47] := by
        have ex := (prime c mem).2.2
        simp [baseSet] at ex
        simp; omega
      simpa [mem,miss,show c ≠ 3 by omega] using h
    · simpa [mem] using h
  have cross : ((2:ℚ)^a + 1)*4194304*(∏ p ∈ X, A p) = 2^a*4710951 := by
    have h : ((2:ℚ)^a + 1)*4194304*(∏ p ∈ X, ((p:ℚ)+1)) = 2^a*4710951*(∏ p ∈ X,(p:ℚ)) := by
      have z := congrArg (Nat.cast : ℕ → ℚ) balance
      push_cast at z
      exact z
    have pp : (∏ p ∈ X, (p:ℚ)) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => by
      exact_mod_cast (prime p hp).1.ne_zero)
    apply mul_right_cancel₀ pp
    rw [mul_assoc,← prod_mul_distrib]
    refine Eq.trans ?_ h
    congr 1
    apply prod_congr rfl
    intro p hp
    have pos := (prime p hp).1.pos
    unfold A
    field_simp
  have tern : (∑ p ∈ X, (p+1).factorization 3) ≤ 1 := by simpa using ordinary 3 (by decide)
  have supply (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c ∈ X ∨ c ∈ [7,37,43,47] then 1 else 0 := by
    simpa [show c ≠ 3 by omega] using ordinary c (by omega)
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (supply c gt).trans (by split <;> decide)
  constructor
  · decide
  · exact tern
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    obtain ⟨pp,gt,_⟩ := prime p hp
    exact ⟨pp,by omega,by omega⟩
  · intro p hp c pc dv
    by_cases le : c ≤ 3
    · have := pc.two_le
      omega
    have pos := pc.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dv
    have bound := single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · have choice := supply c (by omega)
      by_contra h
      rw [if_neg h] at choice
      omega
    · intro h
      have := (pc.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp h
      have := one c (by omega)
      omega
  · intro p hp q hq c hc dp dq
    have pc : Nat.Prime c ∧ 3 < c := by
      rcases hc with h|h
      · obtain ⟨pr,gt,_⟩ := prime c h
        exact ⟨pr,by omega⟩
      · simp at h
        rcases h with rfl|rfl|rfl|rfl <;> norm_num
    by_contra h
    have bound := one c pc.2
    rw [← add_sum_erase X _ hp] at bound
    have ge := single_le_sum (f := fun t : ℕ => (t+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hq⟩)
    have := pc.1.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
    have := pc.1.factorization_pos_of_dvd (by omega : q+1 ≠ 0) dq
    omega
  · intro p hp
    rcases hp with mem | mem
    · have := (prime p mem).2.1
      omega
    · simp at mem
      omega
  · decide
  · have hp : 0 < ∏ p ∈ X, A p := prod_pos (fun p _ => by unfold A; positivity)
    have eq : (2:ℚ)^a * (4194304 * ∏ p ∈ X, A p) < 2^a*4710951 := by
      rw [← cross]
      linarith
    have le := (mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℚ)^a)).mp eq
    norm_num
    linarith
  · have big : (M:ℚ) ≤ (2:ℚ)^a := by
      calc
        _ ≤ (2:ℚ)^150 := by norm_num [M]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp : 0 ≤ ∏ p ∈ X, A p := prod_nonneg (fun p _ => by unfold A; positivity)
    have mp : (0:ℚ) < M := by norm_num [M]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℚ)^a)).mp
    have aux := mul_nonneg (sub_nonneg.mpr big) hp
    norm_num [M] at aux
    unfold M
    push_cast
    linarith only [aux,cross]

private lemma force_prime {R : Finset ℕ} {e p q : ℕ}
    (prime : ∀ x ∈ R, Nat.Prime x)
    (balance : (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x))
    (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬ q ∣ 10395) (div : q ∣ p+1) : q ∈ R := by
  have d : q ∣ 2^e*10395*(∏ x ∈ R, x) := by
    rw [← balance]
    exact dvd_mul_of_dvd_right (div.trans (dvd_prod_of_mem (fun x : ℕ => x+1) hp)) _
  rcases pr.dvd_mul.mp d with left | right
  · rcases pr.dvd_mul.mp left with pow | bad
    · exact (high (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two |>.mp (pr.dvd_of_dvd_pow pow))).elim
    · exact (miss bad).elim
  · have nz : ∀ r ∈ R, r ≠ 0 := fun r hr => (prime r hr).ne_zero
    have pos := pr.factorization_pos_of_dvd (prod_ne_zero_iff.mpr nz) right
    rw [Nat.factorization_prod nz,Finsupp.finsetSum_apply] at pos
    by_contra out
    have zero : (∑ x ∈ R, x.factorization q) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [(prime x hx).factorization]
      simp [show x ≠ q from fun e => out (e ▸ hx)]
    exact (ne_of_gt pos) zero

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
  refine ⟨261, ?_⟩
  intro R prime odd _ _ balance h47 h37 h43 h1663 h103 h563 h6007
  by_contra! large
  let e := ∑ x ∈ R, (x+1).factorization 2
  change 261 < e+13 at large
  have f (p q : ℕ) (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬q ∣ 10395)
      (div : q ∣ p+1) : q ∈ R :=
    force_prime (fun x hx => (prime x hx).1) balance hp pr high miss div
  have h19 := f 37 19 h37 (by norm_num) (by decide) (by decide) (by decide)
  have incl : baseSet ⊆ R := by
    simp [baseSet,insert_subset_iff,h19,h37,h43,h47]
  let X := R \ baseSet
  have split (g : ℕ → ℕ) : (∏ p ∈ R, g p) = (∏ p ∈ baseSet, g p) * (∏ p ∈ X, g p) := by
    rw [mul_comm]
    exact (prod_sdiff incl).symm
  have red : (2^(e+13)+1)*4194304*(∏ p ∈ X, (p+1)) =
      2^(e+13)*4710951*(∏ p ∈ X, p) := by
    change (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x) at balance
    rw [split (fun p => p+1),split (fun p => p),pow_add] at balance
    rw [pow_add]
    norm_num [baseSet,prod_insert] at balance
    linarith only [balance]
  have px : ∀ p ∈ X, p.Prime ∧ 4 ≤ p ∧ p ∉ insert 7 baseSet := by
    intro p hp
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨pr,out⟩ := prime p mem
    have := pr.two_le
    simp at out
    refine ⟨pr,by omega,?_⟩
    simp [miss,show p ≠ 7 by omega]
  have s := residual large px odd red
  apply block X s
  intro p hp
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
  have out := (prime p mem).2
  have absent₄ : p ≠ 6007 := fun e => h6007 (e ▸ mem)
  have absent₃ : p ≠ 1663 := fun e => h1663 (e ▸ mem)
  have absent : p ≠ 103 := fun e => h103 (e ▸ mem)
  have absent₂ : p ≠ 563 := fun e => h563 (e ▸ mem)
  simp [baseSet] at out miss ⊢
  tauto
