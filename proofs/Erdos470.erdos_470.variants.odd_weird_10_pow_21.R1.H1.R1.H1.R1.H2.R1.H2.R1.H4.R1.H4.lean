import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

/- The first two primes beyond 13 determine a seed divisor. Its subset
sums cover every integer from 42 through three fifths of the seed and
all the smaller integers congruent to 2 modulo 4 except the listed gaps. -/
namespace OMA.ElevenThirteen
open Finset ArithmeticFunction

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)
private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]
private def seeds : List ℕ := [138567,167739,211497,226083,269841,187473,236379,252681,286143,305877]
private def gaps : List ℕ := [2,6,10,18,22,26,30,38]
private def holes (M z : ℕ) : Prop := z < 42 ∧ M.testBit z ≠ true
private instance (M z : ℕ) : Decidable (holes M z) := by unfold holes; infer_instance
private def Reach (n z : ℕ) : Prop := ∃ T ⊆ n.divisors, ∑ i ∈ T, i = z
private def Good (M n : ℕ) : Prop := ∀ z, 5*z ≤ 3*n → ¬ holes M z → Reach n z

/-- Every sum from c through n−c has a witness. -/
def Covers (c : ℕ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, c ≤ z → z + c ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {c : ℕ} {A B : Finset ℕ} {n : ℕ} (h : Covers c A n) (ab : A ⊆ B) : Covers c B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {c : ℕ} {A : Finset ℕ} {n d : ℕ} (h : Covers c A n) (hd : d ∉ A)
    (gap : d + 2*c ≤ n) : Covers c (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + c ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

private def mask : List ℕ → ℕ
  | [] => 1
  | x :: xs => let a := mask xs; a ||| (a <<< x)

private theorem witness {L : List ℕ} {z : ℕ} (hL : L.Nodup) (hz : (mask L).testBit z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    change (2^1-1 : ℕ).testBit z = true at hz
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hz
    exact ⟨∅, empty_subset _, by rw [sum_empty]; omega⟩
  | cons d L ih =>
    obtain ⟨hd,hl⟩ := List.nodup_cons.mp hL
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rw [List.toFinset_cons]
    rcases hz with h | ⟨h,hz⟩
    · obtain ⟨T,ht,e⟩ := ih hl h
      exact ⟨T, ht.trans (subset_insert ..), e⟩
    obtain ⟨T,ht,e⟩ := ih hl hz
    exact ⟨insert d T, insert_subset_insert d ht, by
      rw [sum_insert (fun hm => hd (List.mem_toFinset.mp (ht hm))), e]; omega⟩

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 84 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) (cl : c ≤ 42) :
    Covers c (A ∪ L.toFinset) (n+L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) (by have := ok.1; omega)
    have hdis : ∀ v ∈ L, v ∉ insert d A := by
      intro v hv h
      rcases mem_insert.mp h with rfl|h
      · exact hd hv
      exact dis v (List.mem_cons_of_mem _ hv) h
    simpa [add_assoc] using ih step hn hdis ok.2

private def certify (M n : ℕ) (L R : List ℕ) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∣ n) ∧ R.Nodup ∧ (∀ x ∈ R, x ∣ n ∧ x ∉ L.toFinset) ∧
  ((mask L >>> 42) % 2^(L.sum-83) = 2^(L.sum-83)-1) ∧
  (mask L % 2^42 = M) ∧
  growth L.sum R = true ∧ 3*n+210 ≤ 5*(L.sum+R.sum)

private instance certDec (M n : ℕ) (L R : List ℕ) : Decidable (certify M n L R) := by unfold certify; infer_instance

private theorem good_of_cert {M n : ℕ} {L R : List ℕ} (pos : 0 < n) (h : certify M n L R) : Good M n := by
  obtain ⟨hn,ds,nod,dis,bits,small,ok,lim⟩ := h
  have ha : Covers 42 L.toFinset L.sum := by
    intro z lo hi
    apply witness hn
    have hh := congrArg (fun t : ℕ => t.testBit (z-42)) bits
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      Nat.add_sub_of_le lo] at hh
    have hz : z-42 < L.sum-83 := by omega
    simpa only [decide_eq_true hz, Bool.true_and] using hh
  have cov := extend_list ha nod (fun v hv => (dis v hv).2) ok le_rfl
  have inc : L.toFinset ⊆ n.divisors := fun v hv => Nat.mem_divisors.mpr ⟨ds v (List.mem_toFinset.mp hv),pos.ne'⟩
  intro z up nz
  by_cases lo : 42 ≤ z
  · refine (cov.mono (B := n.divisors) ?_) z lo (by omega)
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact inc h
    exact Nat.mem_divisors.mpr ⟨(dis d (List.mem_toFinset.mp h)).1,pos.ne'⟩
  have ok := not_not.mp (fun h => nz ⟨by omega,h⟩)
  rw [← small,Nat.testBit_mod_two_pow,decide_eq_true (show z < 42 by omega),Bool.true_and] at ok
  obtain ⟨T,ht,e⟩ := witness hn ok
  exact ⟨T,ht.trans inc,e⟩

private theorem reach_union {a b k r u : ℕ} (hb : 0 < b) (hk : 0 < k)
    (ab : a ∣ b) (left : ∃ T ⊆ a.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = r)
    (right : Reach b u) : Reach (b*k) (r+u*k) := by
  obtain ⟨T,hT,dis,eq⟩ := left
  obtain ⟨U,hU,eu⟩ := right
  have hp := Nat.mul_pos hb hk
  have dj : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact dis _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left ((Nat.mem_divisors.mp (hT hd)).1.trans ab) _,hp.ne'⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.mem_divisors.mp (hU hx)).1 _,hp.ne'⟩
  rw [sum_union dj,sum_image,eq]
  · rw [← sum_mul,eu]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hk e

private theorem no_gap {M w : ℕ} (h : 42 ≤ w) : ¬ holes M w := fun hw => (Nat.not_lt_of_ge h) hw.1

private theorem Good.grow {M a k : ℕ} (h : Good M a) (kp : 0 < k)
    (large : 5*(42+42*k) ≤ 3*a) : Good M (a*k) := by
  intro z hi nz
  by_cases small : 5*z ≤ 3*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 k,
      (Nat.mul_pos (by omega) kp).ne'⟩,e⟩
  let w := 42+(z-42)%k
  let y := (z-42)/k
  have eq : w+y*k = z := by
    unfold w y
    rw [mul_comm _ k,add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  have wu : w < 42+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  have wl : 42 ≤ w := Nat.le_add_right ..
  obtain ⟨V,hV,eV⟩ := h w (by omega) (no_gap wl)
  have yl : 42 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  let T := V.filter fun v => ¬ k ∣ v
  obtain ⟨u,hu⟩ : k ∣ ∑ x ∈ V with k ∣ x, x := dvd_sum fun x hx => (mem_filter.mp hx).2
  have sw : (∑ x ∈ T, x)+(y+u)*k = z := by
    have hs := sum_filter_add_sum_filter_not V (fun v => k ∣ v) id
    change (∑ x ∈ V with k ∣ x, x)+(∑ x ∈ T, x) = ∑ x ∈ V, x at hs
    rw [hu,eV] at hs
    rw [add_mul,mul_comm u k]; omega
  have yh : 5*(y+u) ≤ 3*a := by
    apply Nat.le_of_mul_le_mul_right _ kp
    rw [mul_assoc 5,mul_assoc 3]; omega
  rw [← sw]
  exact reach_union (by omega) kp dvd_rfl
    ⟨T,(filter_subset _ _).trans hV,fun _ hx => (mem_filter.mp hx).2,rfl⟩ (h _ yh (no_gap (by omega)))

private theorem seed_sound {d : ℕ} (mem : d ∈ seeds) : 138567 ≤ d ∧
    ∃ M, Good M d ∧ ∀ z ∈ List.range 42, z%4 = 2 → holes M z → z ∈ gaps := by
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide,4123101493275,good_of_cert (by decide) (by decide +kernel :
      certify 4123101493275 138567 [1,3,11,13,17,19,33,39,51,57,143,187] [209,221,247,323,429,561,627,663,741,969,2431,2717,3553,4199,7293,8151,10659,12597,46189]),by decide +kernel⟩
  · exact ⟨by decide,4398041790491,good_of_cert (by decide) (by decide +kernel :
      certify 4398041790491 167739 [1,3,11,13,17,23,33,39,51,69,143,187] [221,253,299,391,429,561,663,759,897,1173,2431,3289,4301,5083,7293,9867,12903,15249,55913]),by decide +kernel⟩
  · exact ⟨by decide,4088728647707,good_of_cert (by decide) (by decide +kernel :
      certify 4088728647707 211497 [1,3,11,13,17,29,33,39,51,87,143,187] [221,319,377,429,493,561,663,957,1131,1479,2431,4147,5423,6409,7293,12441,16269,19227,70499]),by decide +kernel⟩
  · exact ⟨by decide,4123088386075,good_of_cert (by decide) (by decide +kernel :
      certify 4123088386075 226083 [1,3,11,13,17,31,33,39,51,93,143,187] [221,341,403,429,527,561,663,1023,1209,1581,2431,4433,5797,6851,7293,13299,17391,20553,75361]),by decide +kernel⟩
  · exact ⟨by decide,4363606554651,good_of_cert (by decide) (by decide +kernel :
      certify 4363606554651 269841 [1,3,11,13,17,33,37,39,51,111,143,187] [221,407,429,481,561,629,663,1221,1443,1887,2431,5291,6919,7293,8177,15873,20757,24531,89947]),by decide +kernel⟩
  · exact ⟨by decide,2198484023323,good_of_cert (by decide) (by decide +kernel :
      certify 2198484023323 187473 [1,3,11,13,19,23,33,39,57,69,143,209] [247,253,299,429,437,627,741,759,897,1311,2717,3289,4807,5681,8151,9867,14421,17043,62491]),by decide +kernel⟩
  · exact ⟨by decide,4123099133979,good_of_cert (by decide) (by decide +kernel :
      certify 4123099133979 236379 [1,3,11,13,19,29,33,39,57,87,143,209] [247,319,377,429,551,627,741,957,1131,1653,2717,4147,6061,7163,8151,12441,18183,21489,78793]),by decide +kernel⟩
  · exact ⟨by decide,1923539007515,good_of_cert (by decide) (by decide +kernel :
      certify 1923539007515 252681 [1,3,11,13,19,31,33,39,57,93,143,209] [247,341,403,429,589,627,741,1023,1209,1767,2717,4433,6479,7657,8151,13299,19437,22971,84227]),by decide +kernel⟩
  · exact ⟨by decide,4395890898971,good_of_cert (by decide) (by decide +kernel :
      certify 4395890898971 286143 [1,3,11,13,23,29,33,39,69,87,143,253] [299,319,377,429,667,759,897,957,1131,2001,3289,4147,7337,8671,9867,12441,22011,26013,95381]),by decide +kernel⟩
  · exact ⟨by decide,2197404514331,good_of_cert (by decide) (by decide +kernel :
      certify 2197404514331 305877 [1,3,11,13,23,31,33,39,69,93,143,253] [299,341,403,429,713,759,897,1023,1209,2139,3289,4433,7843,9269,9867,13299,23529,27807,101959]),by decide +kernel⟩

private theorem Good.mul_power {M n p : ℕ} (h : Good M n) (hp : 0 < p)
    (b : 70*(1+p) ≤ n) (e : ℕ) : Good M (n*p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have := b.trans (Nat.le_mul_of_pos_right n (pow_pos hp e))
    rw [pow_succ, ← mul_assoc]
    exact ih.grow hp (by omega)

private theorem Good.smooth {M n : ℕ} (h : Good M n) (lo : 138567 ≤ n) (k : ℕ)
    (kp : 0 < k) (dk : ∀ p ∈ k.primeFactors, p ≤ 1759) : Good M (n*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases ek : k = 1
    · simpa [ek] using h
    have pk := Nat.minFac_prime ek
    have dv := Nat.minFac_dvd k
    have ku := dk _ (Nat.mem_primeFactors.mpr ⟨pk,dv,kp.ne'⟩)
    have kk := Nat.div_lt_self kp pk.one_lt
    have dd := Nat.primeFactors_mono (Nat.div_dvd_of_dvd dv) kp.ne'
    have ok := ih _ kk (Nat.div_pos (Nat.le_of_dvd kp dv) pk.pos) (fun t ht => dk _ (dd ht))
    have room : 70*(1+k.minFac) ≤ n*(k/k.minFac) := by
      have := Nat.le_mul_of_pos_right n (Nat.div_pos (Nat.le_of_dvd kp dv) pk.pos)
      omega
    simpa only [mul_assoc,Nat.div_mul_cancel dv] using ok.grow pk.pos (by omega)

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : a < p) (ha : 0 < a) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private def Ratio (q D x y : ℕ) : Prop := x ≤ y ∧ q*y ≤ q*x + D*y

private theorem ratio_one {q p : ℕ} (hp : q ≤ p) (i : ℕ) :
    Ratio q 1 (p^i) (geom p i) := by
  have id : p*geom p i + 1 = p*p^i + geom p i := by
    induction i with
    | zero => simp [geom]
    | succ i ih => rw [geom,mul_add,pow_succ' p i]; omega
  have le : p^i ≤ geom p i := by cases i <;> simp [geom]
  have h := Nat.mul_le_mul_right (geom p i-p^i) hp
  rw [Nat.mul_sub, Nat.mul_sub] at h
  exact ⟨le, by omega⟩

private theorem crude {p d x y : ℕ} (h : Ratio p d x y) :
    (p-d)*y ≤ p*x := by
  rw [Nat.sub_mul]
  have := h.2
  omega

private theorem join_le {a b c d u v x y : ℕ} (h : a*x ≤ b*y) (k : c*u ≤ d*v) :
    a*c*(x*u) ≤ b*d*(y*v) := by
  rw [mul_mul_mul_comm a c, mul_mul_mul_comm b d]
  exact Nat.mul_le_mul h k

private theorem geom_pos (p e : ℕ) : 0 < geom p e := by
  induction e with
  | zero => exact Nat.one_pos
  | succ e ih => rw [geom]; omega

/-- At each stage, the size bound makes the next prime small enough
for interval extension. -/
private def ready : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, l => decide (10^21 ≤ n * (n/70)^(k+1)) && ready k (n*l) l

private def first : List ℕ → ℕ
  | [] => 1759
  | p :: _ => p

private def sizeFloor : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k+1, ps => first ps * sizeFloor k ps.tail

private def upper : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, n, s => decide (s ≤ 2*n)
  | k+1, ps, n, s => upper k ps.tail (n*(first ps - 1)) (s*first ps)

private def bez (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | l+1, a, b, u, v => if b = 0 then u else bez s l b (a%b) v ((u+s-(a/b*v)%s)%s)

private def rule (n s z : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  let L := (2*10^21-1)/n
  let w := u*z%s
  let bound := (g*L+w)/s
  decide (¬ g ∣ z) || (decide (u*n % s = g % s) &&
    (decide (bound = 0) || test bound w g))
/-- At the last prime the excess equation is linear. Earlier, the
residual product would need to occupy a bounded congruence class. -/
private def tiny (k n s : ℕ) : Bool :=
  if k = 1 then gaps.all fun z => decide (¬ (2*n-s) ∣ s-z)
  else gaps.all fun z => rule (2*n) s z (fun _ _ _ => false)

/-- A successful branch is deficient, too large, ruled out by the
geometric-series bound, or certified to represent its excess. -/
private def branch (k : ℕ) (ps : List ℕ) (n s : ℕ) : Bool :=
  decide (2*n ≤ s) || decide (10^21 ≤ n * sizeFloor k ps) || upper k ps n s ||
  ((ready k n (first ps) || (decide (k = 1) && decide (70*(1+2*n/(2*n-s)) ≤ n))) &&
    tiny k n s && seeds.any fun d => decide (d ∣ n))

private def powers (r p n s : ℕ) (test : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => decide (10^21 ≤ n*p^(i+1)*r)
  | e+1, i => decide (10^21 ≤ n*p^(i+1)*r) ||
    (test (n*p^(i+1)) (s*geom p (i+1)) && powers r p n s test e (i+1))

private def walk (k : ℕ) (test : List ℕ → ℕ → ℕ → Bool) (n s : ℕ) : List ℕ → Bool
  | [] => branch k [] n s
  | p :: ps => branch k (p::ps) n s ||
      (powers ((p+1)^(k-1)) p n s (test ps) 14 0 && walk k test n s ps)

private def sieve : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, ps, n, s => branch 1 ps n s
  | k+2, ps, n, s => walk (k+2) (sieve (k+1)) n s ps

private def deck : List ℕ := [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753]

private def allRuns (k : ℕ) := powers (13*17^k) 11 3 4 (fun n s => powers (17^k) 13 n s (sieve k deck) 18 0) 20 0

/-- The remaining prime powers occur in order. By hypothesis the largest
prime has exponent one. The arguments n and s aggregate the earlier powers. -/
private inductive Tail (N S : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | last {l n s q : ℕ} (lo : l ≤ q) (pr : Nat.Prime q)
      (defic : s < 2*n) (en : N = n*q) (es : S = s*(q+1)) : Tail N S 1 l n s
  | cons {k l n s p : ℕ} (e : ℕ) (lo : l ≤ p) (pr : Nat.Prime p)
      (rest : Tail N S k (p+1) (n*p^(e+1)) (s*geom p (e+1))) : Tail N S (k+1) l n s

private theorem Tail.ne {N S k l n s : ℕ} (T : Tail N S k l n s) : k ≠ 0 := by cases T <;> omega

private theorem Tail.divides {N S k l n s : ℕ} (T : Tail N S k l n s) : n ∣ N ∧ s ∣ S := by
  induction T with
  | last lo pr de en es => rw [en,es]; exact ⟨dvd_mul_right ..,dvd_mul_right ..⟩
  | cons e lo pr rest ih => exact ⟨(dvd_mul_right ..).trans ih.1,(dvd_mul_right ..).trans ih.2⟩

private theorem Tail.weight {N S k l n s : ℕ} (T : Tail N S k l n s) : n*l^k ≤ N := by
  induction T with
  | last lo pr de en es =>
    rw [en,pow_one]
    exact Nat.mul_le_mul_left _ lo
  | @cons k l n s p e lo pr rest ih =>
    rw [pow_succ' l k,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (lo.trans (Nat.le_self_pow (Nat.succ_ne_zero e) p)))
      (Nat.pow_le_pow_left (by omega : l ≤ p+1) k)).trans ih

private theorem Tail.lift {N S k l n s M a b : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (ok : ready k a b = true) (an : a ≤ n) (bl : b ≤ l) (g : Good M n) :
    Good M N := by
  induction T generalizing a with
  | @last l n s q lo pr de en es =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq,zero_add,pow_one] at ok
    have h : q < a/70 := by
      by_contra! fail
      exact not_le.mpr sz (en ▸ ok.1.trans (Nat.mul_le_mul an fail))
    rw [en]
    exact g.grow pr.pos (by omega)
  | @cons k l n s p e lo pr rest ih =>
    have size := (Tail.weight (Tail.cons e (le_refl p) pr rest)).trans_lt sz
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h : p < a/70 := by
      by_contra! fail
      exact not_le.mpr size (ok.1.trans (Nat.mul_le_mul an (Nat.pow_le_pow_left fail (k+1))))
    exact ih ok.2
      (Nat.mul_le_mul an ((bl.trans lo).trans (Nat.le_self_pow (Nat.succ_ne_zero e) p)))
      (by omega) (g.mul_power pr.pos (by omega) _)

/-- Check that there is no omitted prime between consecutive entries. -/
private def ordered : List ℕ → Bool
  | [] => true
  | p::ps => decide (2 ≤ p ∧ p ≤ 1759 ∧ first ps ≤ 1759) &&
    (List.range' (p+1) (first ps-(p+1))).all (fun q => if q ≤ 41 then decide (¬ q.Prime) else decide (¬ q.Coprime (Nat.factorial 41))) && ordered ps

private theorem ordered_next {ps : List ℕ} (h : ordered ps = true) :
    2 ≤ first ps ∧ ordered ps.tail = true ∧ ∀ q : ℕ, q.Prime → first ps < q → first ps.tail ≤ q := by
  cases ps with
  | nil => exact ⟨by decide,rfl,fun _ _ le => le.le⟩
  | cons p ps =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1.1.1,h.2,?_⟩
    intro q pr lt
    change first ps ≤ q
    change p < q at lt
    by_contra! bad
    have mem : q ∈ List.range' (p+1) (first ps-(p+1)) :=
      List.mem_range'.mpr ⟨q-(p+1),by omega,by omega⟩
    have test := List.all_eq_true.mp h.1.2 q mem
    split at test
    · exact of_decide_eq_true test pr
    · exact of_decide_eq_true test (pr.coprime_iff_not_dvd.mpr (fun d => by have := pr.dvd_factorial.mp d; omega))

set_option maxHeartbeats 6000000 in
private theorem orderedDeck : ordered deck = true := by decide +kernel

private theorem Tail.advance {N S k p n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (p+1) n s) (h : ordered ps = true) (m : first ps ≤ p) :
    Tail N S k (first ps.tail) n s := by
  cases T with
  | last lo pr de en es => exact .last ((ordered_next h).2.2 _ pr (by omega)) pr de en es
  | cons e lo pr rest => exact .cons e ((ordered_next h).2.2 _ pr (by omega)) pr rest

private theorem Tail.deficient {N S k p n s : ℕ} (T : Tail N S k p n s) : s < 2*n := by
  induction T with
  | last lo pr de en es => exact de
  | @cons k l n s p e lo pr rest ih =>
    apply Nat.lt_of_mul_lt_mul_right (a := p^(e+1))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left s (ratio_one (le_refl p) (e+1)).1).trans_lt ih

private theorem Tail.minSize {N S k n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true) : n*sizeFloor k ps ≤ N := by
  induction k generalizing ps n s with
  | zero => exact (T.ne rfl).elim
  | succ k ih => cases T with
  | last lo pr de en es =>
    rw [en,sizeFloor,sizeFloor,mul_one]
    exact Nat.mul_le_mul_left _ lo
  | @cons _ _ _ _ p e lo pr rest =>
    have adv := rest.advance o lo
    rw [sizeFloor,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lo.trans
      (Nat.le_self_pow (Nat.succ_ne_zero e) p)))).trans (ih adv (ordered_next o).2.1)

private theorem Tail.upper_bound {N S k n s a b : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (pa : 0 < a) (bound : a*s ≤ b*n) (u : upper k ps a b = true) : S ≤ 2*N := by
  induction k generalizing n s a b ps with
  | zero => exact (T.ne rfl).elim
  | succ k ih =>
    have lo := (ordered_next o).1
    have pp := Nat.mul_pos pa (show 0 < first ps-1 by omega)
    rw [upper] at u
    cases T with
    | @last _ _ _ q le pr de en es =>
      have cap : b*first ps ≤ 2*(a*(first ps-1)) := of_decide_eq_true u
      have hh := join_le bound (crude (ratio_one le 1))
      simp only [geom,zero_add,pow_one,add_comm 1 q] at hh
      rw [← en,← es] at hh
      apply Nat.le_of_mul_le_mul_left _ pp
      exact hh.trans (by rw [mul_left_comm _ 2]; exact (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ cap))
    | @cons _ _ _ _ p e le pr rest =>
      exact ih (rest.advance o le) (ordered_next o).2.1 pp (join_le bound (crude (ratio_one le (e+1)))) u

/-- Multiplying s*y = n*t+z by u satisfying u*n ≡ gcd(n,s) [MOD s]
    places the tail product in an explicitly bounded progression. -/
private theorem rule_sound {n s t y z : ℕ} {test : ℕ → ℕ → ℕ → Bool}
    (cert : rule n s z test = true) (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (sz : n*t < 2*10^21) (he : s*y = n*t+z) :
    ∃ B w g h, 0 < h ∧ h ≤ B ∧ (h*s-w)/g = t ∧ test B w g = true := by
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  have dg : g ∣ z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) t)).mpr
    (he ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y : g ∣ n*t + z)
  unfold rule at cert
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨hm,tab⟩ := cert.resolve_left (not_not.mpr dg)
  have aux : g*t + u*z%s ≡ u*n*t + u*z [MOD s] :=
    ((show u*n ≡ g [MOD s] from hm).symm.mul_right t).add (Nat.mod_mod _ _)
  rw [mul_assoc u n t, ← mul_add, ← he] at aux
  have dd := Nat.modEq_zero_iff_dvd.mp (aux.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right s y) u)))
  obtain ⟨h, eh⟩ := dd
  rw [mul_comm s] at eh
  have lim : t ≤ (2*10^21-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm t n]; omega)
  have hlim : h ≤ (g*((2*10^21-1)/n)+u*z%s)/s := (Nat.le_div_iff_mul_le hs).mpr
    (eh ▸ Nat.add_le_add_right (Nat.mul_le_mul_left g lim) _)
  have et : (h*s-u*z%s)/g = t := by
    rw [← eh, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left s hn)]
  have hpos : 0 < h := by
    by_contra! hz
    rw [show h = 0 by omega, zero_mul] at eh
    have := Nat.mul_pos (Nat.gcd_pos_of_pos_left s hn) ht
    unfold g at eh
    omega
  exact ⟨_,_,_,h,hpos,hlim,et,tab.resolve_left (Nat.ne_of_gt (hpos.trans_le hlim))⟩
private theorem Tail.exclude {N S k l n s z : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z)
    (np : 0 < N) (ok : tiny k n s = true) : z ∉ gaps := by
  intro mem
  unfold tiny at ok
  split at ok
  · rename_i h
    subst k
    cases T with
    | @last _ _ _ q lo pr de en es =>
      have diff : s-z = (2*n-s)*q := by
        rw [es,en,mul_add,mul_one,← mul_assoc] at eq
        rw [Nat.sub_mul]
        omega
      exact of_decide_eq_true (List.all_eq_true.mp ok z mem) ⟨q,by rw [diff,mul_comm]⟩
    | cons e lo pr rest => exact rest.ne rfl
  · have de := T.deficient
    obtain ⟨t,nt⟩ := T.divides.1
    obtain ⟨y,sy⟩ := T.divides.2
    have sp : 0 < s := Nat.pos_of_dvd_of_pos T.divides.2 (by omega)
    have tp : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega,mul_zero] at nt
      omega
    rw [sy,nt,← mul_assoc] at eq
    obtain ⟨_,_,_,_,_,_,_,bad⟩ := rule_sound (List.all_eq_true.mp ok z mem) (sp.trans de) sp tp
      (by rw [mul_assoc,← nt]; omega) eq
    contradiction

private theorem Tail.finish {N S k n s z : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (up : 5*z ≤ 3*N) (par : z%4 = 2)
    (sm : ∀ p ∈ n.primeFactors, p ≤ 1759) (ok : branch k ps n s = true) : Reach N z := by
  have de := T.deficient
  simp only [branch,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ((big | lim) | bound) | ⟨⟨r,h⟩,seed⟩
  · omega
  · exact absurd (lim.trans (T.minSize o)) (not_le.mpr sz)
  · exact absurd (T.upper_bound o (a := n) (b := s) (by omega) (mul_comm n s).le bound) (not_le.mpr ab)
  have avoid := T.exclude sz ab eq (by omega) h
  obtain ⟨d,mem,div⟩ := List.any_eq_true.mp seed
  obtain ⟨lo,M,g,small⟩ := seed_sound mem
  have dvd := of_decide_eq_true div
  have np : 0 < n := by omega
  have kp := Nat.div_pos (Nat.le_of_dvd np dvd) (by omega : 0 < d)
  have sub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd dvd) np.ne'
  have gn : Good M n := by
    simpa only [Nat.mul_div_cancel' dvd] using g.smooth lo _ kp (fun p hp => sm _ (sub hp))
  have nh : ¬ holes M z := fun bad => avoid (small _ (List.mem_range.mpr bad.1) par bad)
  suffices hN : Good M N from hN _ up nh
  rcases r with r | ⟨rfl,room⟩
  · exact T.lift sz r le_rfl le_rfl gn
  cases T with
  | @last _ _ _ q lo pr de en es =>
    rw [en,es,mul_add,mul_one,← mul_assoc] at ab
    have lim : q ≤ 2*n/(2*n-s) := by
      apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt de)).mpr
      rw [mul_comm,Nat.sub_mul]
      omega
    rw [en]
    exact gn.grow pr.pos (by omega)
  | cons e lo pr rest => exact (rest.ne rfl).elim

private theorem powers_sound {r p n s e i a : ℕ} {test : ℕ → ℕ → Bool} (pr : p.Prime)
    (lim : n*p^(a+1)*r < 10^21) (lo : i ≤ a) (ok : powers r p n s test e i = true) :
    test (n*p^(a+1)) (s*geom p (a+1)) = true := by
  induction e generalizing i with
  | zero =>
    have le := of_decide_eq_true ok
    exact absurd (le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right pr.pos (by omega : i+1 ≤ a+1))))) (not_le.mpr lim)
  | succ e ih =>
    rw [powers,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with bad | ⟨here,next⟩
    · exact absurd (bad.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pr.pos (by omega : i+1 ≤ a+1))))) (not_le.mpr lim)
    rcases lo.eq_or_lt with rfl | gt
    · exact here
    exact ih gt next

private theorem smooth_next {n q : ℕ} (sm : ∀ p ∈ n.primeFactors, p ≤ 1759)
    (pr : q.Prime) (b : q ≤ 1759) (e : ℕ) : ∀ p ∈ (n*q^e).primeFactors, p ≤ 1759 := by
  intro p m
  obtain ⟨pp,dv,nz⟩ := Nat.mem_primeFactors.mp m
  rcases pp.dvd_mul.mp dv with h | h
  · exact sm p (Nat.mem_primeFactors.mpr ⟨pp,h,left_ne_zero_of_mul nz⟩)
  · exact ((Nat.prime_dvd_prime_iff_eq pp pr).mp (pp.dvd_of_dvd_pow h)).le.trans b

private theorem Tail.sieve_sound {N S k n s z : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (up : 5*z ≤ 3*N) (par : z%4 = 2)
    (sm : ∀ p ∈ n.primeFactors, p ≤ 1759)
    (ok : sieve k ps n s = true) : Reach N z := by
  induction k generalizing n s ps with
  | zero => exact (T.ne rfl).elim
  | succ k ih =>
    cases k with
    | zero => exact T.finish o sz ab eq up par sm ok
    | succ k =>
      rw [sieve] at ok
      induction ps with
      | nil => exact T.finish o sz ab eq up par sm ok
      | cons p ps skip =>
        rw [walk,Bool.or_eq_true,Bool.and_eq_true] at ok
        rcases ok with endNow | ⟨test,left⟩
        · exact T.finish o sz ab eq up par sm endNow
        have ord : ordered ps = true := (ordered_next o).2.1
        cases T with
        | @cons _ _ _ _ q e lo pr rest =>
          change p ≤ q at lo
          rcases lo.eq_or_lt with rfl | lt
          · have lim := rest.weight.trans_lt sz
            have bound : p ≤ 1759 := by
              simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at o
              exact o.1.1.2.1
            apply ih (rest.advance o le_rfl) ord (smooth_next sm pr bound _)
            exact powers_sound pr lim (Nat.zero_le _) test
          · apply skip <;> first | exact ord | exact left | exact Tail.cons e ((ordered_next o).2.2 _ pr lt) pr rest

private def total (n : ℕ) := ∑ x ∈ n.divisors, x

private theorem of_prefix {b q : ℕ} (pr : q.Prime)
    (de : total b < 2*b) (cp : b.Coprime q)
    {L : List ℕ} {l n s : ℕ} (Q : l ≤ q) (sorted : L.Pairwise (· < ·))
    (ps : ∀ p ∈ L, Nat.Prime p ∧ l ≤ p ∧ p < q ∧ 0 < b.factorization p)
    (nc : ∀ p, Nat.Prime p → l ≤ p → n.Coprime p)
    (en : b = n*(L.map fun p => p ^ b.factorization p).prod)
    (es : total n = s) :
    Tail (b*q) (total (b*q)) (L.length+1) l n s := by
  induction L generalizing l n s with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one] at en
    subst n s
    refine Tail.last Q pr de rfl ?_
    unfold total
    rw [cp.sum_divisors_mul,← pow_one q,geom_eq pr,geom,geom,zero_add,pow_one,add_comm 1 q]
  | cons p L ih =>
    obtain ⟨pp,lp,pq,ep⟩ := ps p (List.mem_cons_self ..)
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    obtain ⟨plt,ord⟩ := List.pairwise_cons.mp sorted
    refine Tail.cons e lp pp (ih pq ord ?_ ?_ ?_ ?_)
    · intro r hr
      obtain ⟨rr,_,rq,er⟩ := ps r (List.mem_cons_of_mem _ hr)
      exact ⟨rr,plt _ hr,rq,er⟩
    · intro r rr h
      exact (nc r rr (by omega)).mul_left ((small_coprime rr h pp.pos).pow_left _)
    · simpa only [List.map_cons,List.prod_cons,he,mul_assoc] using en
    · unfold total at es ⊢
      rw [((nc p pp lp).pow_right _).sum_divisors_mul,es,geom_eq pp]

private theorem build {b q : ℕ} (pr : q.Prime) (ql : 17 ≤ q)
    (de : total b < 2*b) (cp : b.Coprime q) (bp : 0 < b) (three : 3 ∣ b)
    (eleven : 11 ∣ b) (thirteen : 13 ∣ b) (ht : b.factorization 3 ≤ 1)
    (lower : ∀ p ∈ b.primeFactors, p ≠ 3 → p ≠ 11 → p ≠ 13 → 17 ≤ p)
    (upper : ∀ p ∈ b.primeFactors, p < q) :
    ∃ k a c, Tail (b*q) (total (b*q)) k 17 (3*11^(a+1)*13^(c+1))
      (4*geom 11 (a+1)*geom 13 (c+1)) := by
  let F := ((b.primeFactors.erase 3).erase 11).erase 13
  let L := F.sort (· ≤ ·)
  have m3 : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,three,bp.ne'⟩
  have m11 : 11 ∈ b.primeFactors.erase 3 := Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,eleven,bp.ne'⟩⟩
  have m13 : 13 ∈ (b.primeFactors.erase 3).erase 11 := Finset.mem_erase.mpr
    ⟨by decide,Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,thirteen,bp.ne'⟩⟩⟩
  have h3 : Nat.Prime 3 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h13 : Nat.Prime 13 := by decide
  have lo := h3.factorization_pos_of_dvd bp.ne' three
  have e3 : b.factorization 3 = 1 := by omega
  obtain ⟨a,ea⟩ := Nat.exists_eq_succ_of_ne_zero (h11.factorization_pos_of_dvd bp.ne' eleven).ne'
  obtain ⟨c,ec⟩ := Nat.exists_eq_succ_of_ne_zero (h13.factorization_pos_of_dvd bp.ne' thirteen).ne'
  have sorted : L.Pairwise (· < ·) := F.sortedLT_sort.pairwise
  have ps : ∀ p ∈ L, Nat.Prime p ∧ 17 ≤ p ∧ p < q ∧ 0 < b.factorization p := by
    intro p h
    have memF : p ∈ F := by simpa only [L,← List.mem_toFinset,Finset.sort_toFinset] using h
    obtain ⟨n13,t⟩ := Finset.mem_erase.mp memF
    obtain ⟨n11,t⟩ := Finset.mem_erase.mp t
    obtain ⟨n3,m⟩ := Finset.mem_erase.mp t
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    exact ⟨pp,lower p m n3 n11 n13,upper p m,pp.factorization_pos_of_dvd bp.ne' d⟩
  have en : b = 3*11^(a+1)*13^(c+1)*(L.map fun p => p^b.factorization p).prod := by
    rw [← List.prod_toFinset _ (F.sort_nodup _), F.sort_toFinset]
    have e := Nat.prod_factorization_pow_eq_self bp.ne'
    rw [Finsupp.prod,Nat.support_factorization] at e
    rw [← Finset.mul_prod_erase _ _ m3,← Finset.mul_prod_erase _ _ m11,← Finset.mul_prod_erase _ _ m13] at e
    simpa only [e3,ea,ec,pow_one,mul_assoc,F] using e.symm
  have nc : ∀ p, p.Prime → 17 ≤ p → (3*11^(a+1)*13^(c+1)).Coprime p := by
    intro p pp l
    exact ((small_coprime pp (by omega : 3 < p) (by decide)).mul_left
      ((small_coprime pp (by omega : 11 < p) (by decide)).pow_left _)).mul_left
      ((small_coprime pp (by omega : 13 < p) (by decide)).pow_left _)
  refine ⟨_,a,c,of_prefix pr de cp ql sorted ps nc en ?_⟩
  have cp13 := ((by decide : Nat.Coprime 3 13).mul_left ((by decide : Nat.Coprime 11 13).pow_left (a+1))).pow_right (c+1)
  have cp11 := (by decide : Nat.Coprime 3 11).pow_right (a+1)
  rw [total,cp13.sum_divisors_mul,cp11.sum_divisors_mul,geom_eq h11,geom_eq h13]
  have v : ∑ d ∈ (3:ℕ).divisors, d = 4 := by decide +kernel
  rw [v]

private theorem starts {N S k a c z : ℕ}
    (T : Tail N S k 17 (3*11^(a+1)*13^(c+1)) (4*geom 11 (a+1)*geom 13 (c+1)))
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (up : 5*z ≤ 3*N) (odd : Odd N)
    (ok : ∀ k ∈ List.range 15, 0 < k → allRuns k = true) : Reach N z := by
  have lo11 := Nat.le_self_pow (Nat.succ_ne_zero a) 11
  have lo13 := Nat.le_self_pow (Nat.succ_ne_zero c) 13
  have small : k < 15 := by
    by_contra! bad
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 lo11) lo13)
      (Nat.pow_le_pow_right (show 0 < 17 by decide) bad)
    exact absurd (low.trans_lt (T.weight.trans_lt sz)) (by decide)
  have h11 : Nat.Prime 11 := by decide
  have h13 : Nat.Prime 13 := by decide
  have lim := T.weight.trans_lt sz
  have size := (Nat.mul_le_mul_right (17^k) (Nat.mul_le_mul_left (3*11^(a+1)) lo13)).trans_lt lim
  rw [mul_assoc] at size
  have runs := ok k (List.mem_range.mpr small) (Nat.pos_of_ne_zero T.ne)
  have r := powers_sound h11 size (Nat.zero_le a) runs
  have test := powers_sound h13 lim (Nat.zero_le c) r
  have par : z%4 = 2 := by
    have div4 : 4 ∣ S := (dvd_mul_of_dvd_left (dvd_mul_right ..) _).trans T.divides.2
    rw [eq] at div4
    rw [Nat.odd_iff] at odd
    omega
  have sm3 : ∀ p ∈ (3:ℕ).primeFactors, p ≤ 1759 := by
    intro p mem
    have := Nat.le_of_dvd (by decide : 0 < 3) (Nat.mem_primeFactors.mp mem).2.1
    omega
  exact Tail.sieve_sound (ps := deck) T orderedDeck sz ab eq up par
    (smooth_next (smooth_next sm3 h11 (by decide) _) h13 (by decide) _) test
private theorem emit {n z : ℕ} {E : ℤ} (w : Reach n z) (small : 5*z ≤ 3*n)
    (pos : 0 < n) (cast : (z:ℤ) = E) :
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T,sub,e⟩ := w
  refine ⟨T,?_,by rw [← Nat.cast_sum,e,cast]⟩
  intro d mem
  have le : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) mem
  exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors (sub mem), by omega⟩,
    by omega⟩

private theorem excess_size {b q z : ℕ} (pr : q.Prime) (cp : b.Coprime q) (ql : 17 ≤ q)
    (de : total b < 2*b) (eq : total (b*q) = 2*(b*q)+z) : 5*z ≤ 3*(b*q) := by
  have geomQ : total q = q+1 := by
    unfold total
    rw [← pow_one q,geom_eq pr,geom,geom,zero_add,pow_one,add_comm 1 q]
  have sum : total (b*q) = total b*(q+1) := by
    rw [← geomQ]
    exact cp.sum_divisors_mul
  have upper := Nat.mul_le_mul_right (q+1) de.le
  have bound := Nat.mul_le_mul_left b ql
  rw [mul_add (2*b),mul_one,mul_assoc,← sum,eq] at upper
  omega

/- Independent checks bound kernel memory for the possible numbers of
remaining primes, including the last single-power prime. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run1 : allRuns 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run2 : allRuns 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run3 : allRuns 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run4 : allRuns 4 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run5 : allRuns 5 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run6 : allRuns 6 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run7 : allRuns 7 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run8 : allRuns 8 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run9 : allRuns 9 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run10 : allRuns 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run11 : allRuns 11 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run12 : allRuns 12 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run13 : allRuns 13 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private theorem run14 : allRuns 14 = true := by decide +kernel

private theorem accepted : ∀ k ∈ List.range 15, 0 < k → allRuns k = true := by
  intro k hk pos
  have bound := List.mem_range.mp hk
  interval_cases k
  · exact run1
  · exact run2
  · exact run3
  · exact run4
  · exact run5
  · exact run6
  · exact run7
  · exact run8
  · exact run9
  · exact run10
  · exact run11
  · exact run12
  · exact run13
  · exact run14

end OMA.ElevenThirteen

set_option maxHeartbeats 1200000 in
open OMA.ElevenThirteen ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro b q ht hf hv h11 h13 hb pr _ cp top n sz odd ab hd th _ E _ _ _ _ _ _ _
  have bp : 0 < b := by omega
  have q13 := top 13 (Nat.mem_primeFactors.mpr ⟨by decide,h13,bp.ne'⟩)
  have ql : 17 ≤ q := by
    by_contra! sm
    interval_cases q <;> exact absurd pr (by decide)
  have three : 3 ∣ b := by
    have h3 : Nat.Prime 3 := by decide
    rcases h3.dvd_mul.mp th with d | d
    · exact d
    · exact absurd ((Nat.prime_dvd_prime_iff_eq h3 pr).mp d) (by omega)
  have low : ∀ p ∈ b.primeFactors, p ≠ 3 → p ≠ 11 → p ≠ 13 → 17 ≤ p := by
    intro p m h3 e11 e13
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    by_contra! sm
    have smallPrimes : ∀ p ∈ List.range 17, p.Prime → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by decide
    rcases smallPrimes p (List.mem_range.mpr sm) pp with rfl | rfl | rfl | rfl | rfl | rfl
    · have bad : 2 ∣ n := d.trans (dvd_mul_right ..)
      exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr bad)
    · exact h3 rfl
    · exact hf d
    · exact hv d
    · exact e11 rfl
    · exact e13 rfl
  have de : total b < 2*b := by
    have defb := hd b (Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by have := Nat.mul_le_mul_left b pr.two_le; unfold n; omega⟩)
    change ∑ i ∈ b.properDivisors, i < b at defb
    rw [total,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  obtain ⟨k,a,c,T⟩ := build pr ql de cp bp three h11 h13 ht low top
  have abundant : 2*n < total n := by
    change n < ∑ x ∈ n.properDivisors, x at ab
    rw [total,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  let z := total n - 2*n
  have eq : total n = 2*n+z := by dsimp [z]; omega
  have small := excess_size pr cp ql de eq
  have reach := starts T sz abundant eq small odd accepted
  apply emit reach small (Nat.mul_pos bp pr.pos)
  change (z:ℤ) = (sigma 1 n : ℤ) - 2*n
  rw [sigma_one_apply]
  change (z:ℤ) = (total n : ℤ)-2*n
  omega
