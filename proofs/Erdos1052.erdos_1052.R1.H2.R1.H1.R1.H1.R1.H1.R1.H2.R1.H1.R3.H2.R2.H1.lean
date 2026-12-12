import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2

/-!
# The least seven residual primes

For @alanaut24's prefix reduction, first take a prime divisor q ≡ 2 (mod 3)
of (2^a+1)/3. It is larger than 2^80 and uses up one of the four available
factors of 3 in the shifts. It cannot itself divide any shift. Deleting q
therefore leaves the same support rule, with at most three factors of 3 and
a negligible change in the product. See also @muhuuh's valuation argument
in the sibling reduction.

The scan chooses primes in increasing order. H records earlier primes still
available as divisors of shifts. With three factors of 3 left there are at
most four dyadic families not using H. We charge each supported shift n a
cost of 2/n for its whole path, by @adammcarter's path bound. If the current
product relative to the target is 1-a/b, the remaining shifts exceed b/a and
their total cost must reach a/b up to rounding. The first seven choices are
forced by this test and trial division. The scan checks only proper gcds.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace SevenPrimes

private def M : ℕ := 10^12
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def screen (m p : ℕ) : Bool :=
  let d := Nat.gcd p m
  d == 1 || d == p

private def keep (p : ℕ) : Bool :=
  p != 23 && p != 137 && p != 547 &&
  screen 1947 p && screen 15 p && screen 64883 p && screen 2261 p && screen 1073 p

private def seeds (j u : ℕ) : List ℕ → List ℕ
  | [] => if j = 0 then [1] else if j = 1 then [1,3] else if j = 2 then [1,3,9] else [1,3,9,27]
  | h :: t =>
    let l := seeds j u t
    l ++ (l.filter (fun v => h*v ≤ u)).map (h * ·)

private def dyads (lo u : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n =>
    if u < n then [] else
    let l := dyads lo u k (2*n)
    if decide (lo < n) && keep (n-1) then n :: l else l

private def roots (j lo u : ℕ) (H : List ℕ) :=
  (seeds j u H).flatMap fun v => dyads lo u 24 (2*v)

private def cost (l : List ℕ) (x : ℕ) : ℕ :=
  ((l.filter (fun n => x ≤ n)).map fun n => 2*M/n+1).sum

private def tail (u : ℕ) (H : List ℕ) : ℕ := 2 + (2*H.length + 16)*M/u

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: H.filter (fun h => n % h != 0)

private def left (j n : ℕ) : ℕ :=
  if n % 27 = 0 then 0 else if n % 9 = 0 then j-2 else if n % 3 = 0 then j-1 else j

private def scan : ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | k+1, L, H, j, lo, a, b =>
    let u := 100*b/a
    let l := roots j (max lo (b/a)) u H
    let g := a*M/b
    let t := tail u H
    decide (0 < u ∧ u < 2^24 ∧ t < g) && l.all fun n =>
      decide (t + cost l n < g) ||
      (L == [31,19,13,11,7,5] && (n == 38 || n == 44)) ||
      scan k ((n-1) :: L) (nextH H n) (left j n) n (a*n-b) (b*(n-1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem certificate : scan 15 [] [] 3 4 115 243 = true := by
  decide +kernel

private lemma screen_ok (m : ℕ) {p : ℕ} (hp : p.Prime) : screen m p = true := by
  simpa [screen] using hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m)

private lemma seed_mem {u j v : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h) (hv : v ≤ u)
    (dv : v ∣ 3^j * H.prod) : v ∈ seeds j u H := by
  induction H generalizing v with
  | nil =>
    simp only [List.prod_nil,mul_one] at dv
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dv
    interval_cases j <;> interval_cases i <;> simp [seeds,pow_two]
  | cons h t ih =>
    have ph := good h (by simp)
    have tg : ∀ q ∈ t, Nat.Prime q := fun q hq => good q (by simp [hq])
    have dv' : v ∣ h * (3^j * t.prod) := by
      simpa only [List.prod_cons,mul_left_comm (3^j) h] using dv
    simp only [seeds,List.mem_append]
    by_cases d : h ∣ v
    · obtain ⟨w,rfl⟩ := d
      have hw : w ≤ u := le_trans (Nat.le_mul_of_pos_left w ph.pos) hv
      exact Or.inr (List.mem_map.mpr ⟨w,List.mem_filter.mpr
        ⟨ih tg hw (Nat.dvd_of_mul_dvd_mul_left ph.pos dv'),decide_eq_true hv⟩,rfl⟩)
    · exact Or.inl (ih tg hv ((ph.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv'))

private def Supported (j : ℕ) (H : List ℕ) (n : ℕ) : Prop :=
  n.factorization 3 ≤ j ∧
  ∀ c : ℕ, c.Prime → c ∣ n → c = 2 ∨ c = 3 ∨ (c ∈ H ∧ ¬c^2 ∣ n)

private lemma odd_part {u j n : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h) (hn : 0 < n) (even : 2 ∣ n)
    (supp : Supported j H n) (le : n ≤ u) :
    ∃ v ∈ seeds j u H, ∃ i : ℕ, n = 2^i * (2*v) := by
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
  refine ⟨v,seed_mem cap good (le_trans (Nat.le_of_dvd hn dv) le) seed,?_⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at eq; exact (odd.not_two_dvd_nat (eq ▸ even)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ,mul_assoc]⟩

private lemma dyad_mem {lo u n v i k : ℕ} (h : n = 2^i * v) (le : n ≤ u)
    (lt : lo < n) (pass : keep (n-1) = true) (fuel : i < k) : n ∈ dyads lo u k v := by
  induction k generalizing i v with
  | zero => omega
  | succ k ih =>
    have vu : v ≤ u := le_trans (Nat.le_mul_of_pos_left v (by positivity : 0 < 2^i)) (h ▸ le)
    rw [dyads,if_neg (not_lt.mpr vu)]
    cases i with
    | zero => simp only [pow_zero,one_mul] at h; subst v; simp [lt,pass]
    | succ j =>
      rw [pow_succ,mul_assoc] at h
      have mem := ih h (by omega)
      split <;> simp [mem]

private lemma root_mem {lo u j p : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (out : p ∉ ({23,137,547} : Finset ℕ)) (even : 2 ∣ p+1) (supp : Supported j H (p+1))
    (lt : lo < p+1) (le : p+1 ≤ u) (bound : u < 2^24) :
    p+1 ∈ roots j lo u H := by
  obtain ⟨v,hv,i,e⟩ := odd_part cap good (by omega) even supp le
  refine List.mem_flatMap.mpr ⟨v,hv,dyad_mem e le lt ?_ ?_⟩
  · simp at out
    simp [keep,screen_ok _ hp,out.1,out.2.1,out.2.2]
  · have h : 2^i ∣ p+1 := e ▸ dvd_mul_right _ _
    by_contra! bad
    exact (not_le_of_gt bound) ((Nat.pow_le_pow_right (by decide) bad).trans
      ((Nat.le_of_dvd (by omega) h).trans le))

private def W (n : ℕ) : ℚ := 2 / (n : ℚ)

private lemma cover {T : Finset ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ n ∈ T, P n ∨ Q n) {a b : ℚ}
    (pa : ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, P n) → ∑ n ∈ X, W n ≤ a)
    (qb : ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, Q n) → ∑ n ∈ X, W n ≤ b) :
    ∑ n ∈ T, W n ≤ a+b := by
  rw [← sum_filter_add_sum_filter_not T P]
  exact add_le_add (pa _ (filter_subset _ _) fun _ hn => (mem_filter.mp hn).2)
    (qb _ (filter_subset _ _) fun n hn => (h n (mem_filter.mp hn).1).resolve_left (mem_filter.mp hn).2)

private lemma dyad_sum {v u : ℕ} (hu : 0 < u) (T : Finset ℕ) (le : ∀ n ∈ T, u ≤ n)
    (form : ∀ n ∈ T, ∃ i : ℕ, n = 2^i * (2*v)) : ∑ n ∈ T, W n ≤ 4 / (u : ℚ) := by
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

private lemma roots_tail {j u : ℕ} {H : List ℕ} (cap : j ≤ 3) (hu : 0 < u)
    (T : Finset ℕ) (ok : ∀ n ∈ T, u < n ∧ 2 ∣ n ∧ Supported j H n)
    (unique : ∀ n ∈ T, ∀ m ∈ T, ∀ h ∈ H, h ∣ n → h ∣ m → n = m) :
    ∑ n ∈ T, W n ≤ (2*(H.length : ℚ) + 16) / (u : ℚ) := by
  classical
  rw [add_div]
  apply cover (fun n => ∃ h ∈ H, h ∣ n) (fun n => ¬∃ h ∈ H, h ∣ n) (fun _ _ => em _)
  · intro X sub h
    choose! f mem dv using h
    have card : X.card ≤ H.length := by
      refine le_trans (card_le_card_of_injOn f (t := H.toFinset) ?_ ?_) (List.toFinset_card_le _)
      · exact fun x hx => List.mem_toFinset.mpr (mem _ hx)
      · intro x hx y hy e
        exact unique x (sub hx) y (sub hy) (f x) (mem _ hx) (dv _ hx) (e.symm ▸ dv y hy)
    calc ∑ n ∈ X, W n ≤ ∑ _n ∈ X, 2 / (u : ℚ) := by
            refine sum_le_sum (fun n hn => div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
            exact_mod_cast (ok n (sub hn)).1.le
         _ = 2*(X.card : ℚ) / u := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := by gcongr
  · intro X sub ns
    let D (v n : ℕ) := ∃ i : ℕ, n = 2^i * (2*v)
    have forms : ∀ n ∈ X, D 1 n ∨ D 3 n ∨ D 9 n ∨ D 27 n := by
      intro n hn
      obtain ⟨gt,even,supp⟩ := ok n (sub hn)
      have empty : Supported 3 [] n := by
        refine ⟨supp.1.trans cap,?_⟩
        intro c pc dv
        rcases supp.2 c pc dv with h | h | ⟨h,_⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact (ns n hn ⟨c,h,dv⟩).elim
      obtain ⟨v,hv,eq⟩ := odd_part (le_refl 3) (fun _ h => by simp at h) (by omega) even empty (le_refl n)
      simp [seeds] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl eq
      · exact Or.inr (Or.inl eq)
      · exact Or.inr (Or.inr (Or.inl eq))
      · exact Or.inr (Or.inr (Or.inr eq))
    have bound : ∀ v : ℕ, ∀ Y : Finset ℕ, Y ⊆ X → (∀ n ∈ Y, D v n) → ∑ n ∈ Y, W n ≤ 4 / (u : ℚ) :=
      fun _ Y s => dyad_sum hu Y (fun n hn => (ok n (sub (s hn))).1.le)
    rw [show 16/(u : ℚ) = 4/u + (4/u + (4/u + 4/u)) by ring]
    apply cover (D 1) (fun n => D 3 n ∨ D 9 n ∨ D 27 n) forms (bound 1)
    intro Y s decomp
    apply cover (D 3) (fun n => D 9 n ∨ D 27 n) decomp (fun Z t => bound 3 Z (t.trans s))
    intro Z t forms'
    apply cover (D 9) (D 27) forms'
    · exact fun V h => bound 9 V (h.trans (t.trans s))
    · exact fun V h => bound 27 V (h.trans (t.trans s))

private structure State (j : ℕ) (H : List ℕ) (lo a b : ℕ) (P : Finset ℕ) : Prop where
  cap : j ≤ 3
  ternary : ∑ p ∈ P, (p+1).factorization 3 ≤ j
  good : ∀ h ∈ H, Nat.Prime h
  simple : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ lo < p+1
  support : ∀ p ∈ P, ∀ c : ℕ, Nat.Prime c → c ∣ p+1 →
    c = 2 ∨ c = 3 ∨ ((c ∈ P ∨ c ∈ H) ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c : ℕ, (c ∈ P ∨ c ∈ H) → c ∣ p+1 → c ∣ q+1 → p = q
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
    split_ifs with many nine three
    · have div : 3^3 ∣ p+1 := Nat.dvd_of_mod_eq_zero many
      have ge := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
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

private lemma path_loss (Q : Finset ℕ) (high : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, W (q+1)) ≤ (∏ q ∈ Q, B q)⁻¹ := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q np ih =>
    specialize ih (fun q hq => high q (mem_insert_of_mem hq))
    have hp : (2 : ℚ) ≤ p := by exact_mod_cast high p (mem_insert_self p Q)
    have eq : (B p)⁻¹ = 1 - W (p+1) := by
      simp only [B,W,inv_div,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    have pos : 0 ≤ 1 - W (p+1) := by
      rw [← eq]; unfold B
      exact inv_nonneg.mpr (div_nonneg (by positivity) (by linarith))
    rw [sum_insert np,prod_insert np,mul_inv,eq]
    have nn : 0 ≤ ∑ q ∈ Q, W (q+1) := sum_nonneg (fun _ _ => by unfold W; positivity)
    have pn : 0 ≤ W (p+1) := by unfold W; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    nlinarith [mul_nonneg pn nn]

private lemma State.loss (s : State j H lo a b P) :
    ∃ T : Finset ℕ,
      (∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) ∧
      (a : ℚ) / b ≤ 1 / (M : ℚ) + ∑ n ∈ T, W n := by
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
  have path : (∏ p ∈ P, A p) ≤ ∏ q ∈ Q, B q := by
    refine path_bound f B P.card P rfl (fun p hp => (s.simple p hp).1.pos) ?_ ?_
      (fun p hp => one_add_le_B (high p hp)) ?_
    · intro p hp h
      have := s.step hp h ((hf p).1 h)
      have := high (f p) h
      omega
    · intro p hp q hq h e
      apply s.unique _ hp _ hq (f p) (Or.inl h) ((hf p).1 h)
      rw [e] at h ⊢
      exact (hf q).1 h
    · intro p hp h
      exact B_step (high _ h) (s.step hp h ((hf p).1 h))
  refine ⟨Q.image (· + 1),?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨mem,out⟩ := mem_filter.mp hp
    exact ⟨p,mem,rfl,s.root mem ((hf p).2 out)⟩
  · rw [sum_image (fun x _ y _ e => Nat.add_right_cancel e)]
    have ge := path_loss Q (fun q h => high _ (mem_filter.mp h).1)
    obtain ⟨ap,ab⟩ := s.pos
    have bp : 0 < b := by omega
    have mp : 0 < M := by decide
    have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast ab.le))
    have bpq : 0 < ∏ q ∈ Q, B q := by
      apply prod_pos
      intro q hq
      have h : (2 : ℚ) ≤ q := by exact_mod_cast high q (mem_filter.mp hq).1
      exact div_pos (by positivity) (by linarith)
    have loss : (∏ q ∈ Q, B q)⁻¹ ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) := by
      rw [inv_eq_one_div,div_le_iff₀ bpq]
      exact s.big.trans (mul_le_mul_of_nonneg_left path (mul_nonneg (by positivity) non))
    have nn : 0 ≤ (1 / (M : ℚ)) * ((a : ℚ) / b) := by positivity
    linarith

private lemma roundup {n d : ℕ} (hd : 0 < d) :
    (n : ℚ) / d ≤ ((↑(n/d+1) : ℚ)) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show n ≤ (n/d+1)*d by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hd).le)

private lemma list_cost (l : List ℕ) (X : Finset ℕ) (sub : ∀ n ∈ X, n ∈ l)
    (pos : ∀ n ∈ X, 0 < n) :
    (∑ n ∈ X, W n) * (M : ℚ) ≤ ((l.map fun n => 2*M/n+1).sum : ℕ) := by
  induction l generalizing X with
  | nil =>
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn => by simpa using sub n hn)
    simp [this]
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    by_cases h : n ∈ X
    · have key := ih (X.erase n) (fun m hm => (List.mem_cons.mp (sub m (mem_of_mem_erase hm))).resolve_left
        (mem_erase.mp hm).1) (fun _ hm => pos _ (mem_of_mem_erase hm))
      rw [← add_sum_erase X W h,add_mul]
      refine add_le_add ?_ key
      have eq : W n * (M : ℚ) = ((↑(2*M) : ℚ)) / n := by unfold W; push_cast; ring
      rw [eq]
      simpa only [Nat.cast_add,Nat.cast_one] using roundup (n := 2*M) (pos n h)
    · refine le_trans (ih X ?_ pos) (le_add_of_nonneg_left (by positivity))
      intro m hm
      exact (List.mem_cons.mp (sub m hm)).resolve_left (fun e => h (e ▸ hm))

private lemma State.threshold (s : State j H lo a b P)
    {u : ℕ} (hu : 0 < u) (l : List ℕ)
    (contains : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l) :
    a*M/b ≤ tail u H + (l.map fun n => 2*M/n+1).sum := by
  obtain ⟨T,prop,loss⟩ := s.loss
  have mp : 0 < M := by decide
  have bp : 0 < b := lt_trans s.pos.1 s.pos.2
  have ht : ∑ n ∈ T.filter (fun n => u < n), W n ≤
      (2*(H.length : ℚ) + 16) / (u : ℚ) := by
    apply roots_tail s.cap hu
    · intro n hn
      obtain ⟨mem,gt⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact ⟨gt,s.even hp,supp⟩
    · intro n hn m hm c hc d e
      obtain ⟨p,hp,rfl,_⟩ := prop n (mem_filter.mp hn).1
      obtain ⟨q,hq,rfl,_⟩ := prop m (mem_filter.mp hm).1
      exact congrArg (·+1) (s.unique p hp q hq c (Or.inr hc) d e)
  have hs : (∑ n ∈ T.filter (fun n => ¬ u < n), W n) * (M : ℚ) ≤
      ((l.map fun n => 2*M/n+1).sum : ℕ) := by
    apply list_cost
    · intro n hn
      obtain ⟨mem,le⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact contains _ hp supp (le_of_not_gt le)
    · intro n hn
      obtain ⟨p,_,rfl,_⟩ := prop n (mem_filter.mp hn).1
      omega
  have tf : ((2*(H.length : ℚ) + 16) / u) * M + 1 ≤ (tail u H : ℚ) := by
    have h := roundup (n := (2*H.length+16)*M) hu
    unfold tail
    push_cast at h ⊢
    rw [div_mul_eq_mul_div]
    linarith
  have fl : (↑(a*M/b) : ℚ) ≤ (a : ℚ)/b * M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*M) b
  rw [← sum_filter_add_sum_filter_not T (fun n => u < n)] at loss
  have hl := mul_le_mul_of_nonneg_right loss (by positivity : (0 : ℚ) ≤ M)
  have tt := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℚ) ≤ M)
  rw [add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0)] at hl
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_add]
  linarith

private def Prefix (X : Finset ℕ) : Prop :=
  ∃ q ∈ ({37,43} : Finset ℕ),
    insert q ({5,7,11,13,19,31} : Finset ℕ) ⊆ X ∧
    (∀ p ∈ X, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31} : Finset ℕ))

private lemma sound (k : ℕ) (L : List ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({23,137,547} : Finset ℕ))
    (pass : scan k L H j lo a b = true) : Prefix (P ∪ L.toFinset) := by
  induction k generalizing L H j lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 100*b/a
    let l := roots j (max lo (b/a)) u H
    change (decide (0 < u ∧ u < 2^24 ∧ tail u H < a*M/b) && l.all (fun n =>
      decide (tail u H + cost l n < a*M/b) ||
      (L == [31,19,13,11,7,5] && (n == 38 || n == 44)) ||
      scan k ((n-1) :: L) (nextH H n) (left j n) n (a*n-b) (b*(n-1)))) = true at pass
    obtain ⟨check,branches⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨hu,ur,low⟩ := of_decide_eq_true check
    have inside : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l := by
      intro p hp sup le
      exact root_mem s.cap s.good (s.simple p hp).1 (out p hp) (s.even hp) sup (s.lower hp) le ur

    have some_small : ∃ p ∈ P, p+1 ≤ u := by
      by_contra! h
      have key := s.threshold hu [] (fun p hp _ le => (not_le_of_gt (h p hp) le).elim)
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
    have branch := List.all_eq_true.mp branches (p+1) mem
    simp only [Bool.or_eq_true_iff,Nat.add_sub_cancel] at branch
    rcases branch with (done|found)|recu
    · exfalso
      apply (not_le_of_gt (of_decide_eq_true done))
      apply s.threshold hu (l.filter (fun n => p+1 ≤ n))
      intro r hr sp le
      exact List.mem_filter.mpr ⟨inside r hr sp le,decide_eq_true (Nat.add_le_add_right (first r hr) 1)⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true_iff] at found
      obtain ⟨rfl,hit⟩ := found
      have pat : [31,19,13,11,7,5].toFinset = ({5,7,11,13,19,31} : Finset ℕ) := by decide
      rw [pat]
      refine ⟨p,by simp; omega,insert_subset (mem_union_left _ hp) subset_union_right,?_⟩
      intro r hr le
      rcases mem_union.mp hr with mem|mem
      · exact mem_insert.mpr (Or.inl (by have := first r mem; omega))
      · exact mem_insert_of_mem mem
    · have res := ih (p::L) (s.remove hp first) (fun r hr => out r (mem_of_mem_erase hr)) recu
      have same : P.erase p ∪ (p::L).toFinset = P ∪ L.toFinset := by
        ext r
        simp only [mem_union,mem_erase,List.mem_toFinset,List.mem_cons]
        by_cases e : r = p
        · subst r; simp [hp]
        · simp [e]
      exact same ▸ res

private lemma mod_nine {a : ℕ} (hmod : a % 6 = 5) : (2 ^ a + 1) % 9 = 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 6 * k + 5 := ⟨a / 6, by omega⟩
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma fac_three_of_mod_nine {N : ℕ} (h : N % 9 = 6) : N.factorization 3 = 1 := by
  have hne : N ≠ 0 := by omega
  have h1 : 3 ^ 1 ∣ N := by norm_num; omega
  have h2 : ¬ 3 ^ 2 ∣ N := by norm_num; omega
  rw [Nat.prime_three.pow_dvd_iff_le_factorization hne] at h1 h2
  omega

private lemma two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pr := Nat.minFac_prime (by omega : n ≠ 1)
    have dv := Nat.minFac_dvd n
    by_cases eq : n.minFac % 3 = 2
    · exact ⟨_,pr,dv,eq⟩
    obtain ⟨m,hm⟩ := dv
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hm; omega)
    have lt : m < n := by
      have := Nat.mul_le_mul_right m pr.two_le
      omega
    have mod : m % 3 = 2 := by
      have key := Nat.mul_mod n.minFac m 3
      rw [← hm,h] at key
      have lo : n.minFac % 3 ≤ 1 := by omega
      interval_cases n.minFac % 3 <;> simp at key
      omega
    obtain ⟨q,pq,dq,rq⟩ := ih m lt mod
    exact ⟨q,pq,dvd_trans dq (by rw [hm]; exact dvd_mul_left ..),rq⟩

private lemma reserve {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p))
    (hmod : a % 6 = 5) :
    ∃ q ∈ P, q ∣ 2^a+1 ∧ (∑ p ∈ P.erase q, (p+1).factorization 3) ≤ 3 ∧
      ∀ r : ℕ, 3 < r → (∑ p ∈ P.erase q, (p+1).factorization r) ≤
        if r ∈ P.erase q then 1 else 0 := by
  have hPne : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1ne : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hA : 2 ^ a + 1 ≠ 0 := by positivity
  have hB : 2 ^ (a + 1) ≠ 0 := by positivity
  have hprod1 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1ne
  have hprod : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hPne
  have hfacL : ∀ r, ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization r =
      (2 ^ a + 1).factorization r + (256 : ℕ).factorization r +
        ∑ p ∈ P, (p + 1).factorization r := by
    intro r
    rw [Nat.factorization_mul (by positivity) hprod1, Nat.factorization_mul hA (by norm_num),
      Nat.factorization_prod hP1ne]
    simp [Finset.sum_apply]
  have hfacR : ∀ r, (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization r =
      (2 ^ (a + 1)).factorization r + (243 : ℕ).factorization r +
        ∑ p ∈ P, p.factorization r := by
    intro r
    rw [Nat.factorization_mul (by positivity) hprod, Nat.factorization_mul hB (by norm_num),
      Nat.factorization_prod hPne]
    simp [Finset.sum_apply]
  -- valuations at 3
  have E3 : ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization 3 =
      (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization 3 := by rw [E]
  have v3A : (2 ^ a + 1).factorization 3 = 1 := fac_three_of_mod_nine (mod_nine hmod)
  have v3C : (256 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have v3B : (2 ^ (a + 1)).factorization 3 = 0 := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization]
  have v3D : (243 : ℕ).factorization 3 = 5 := by
    rw [show (243 : ℕ) = 3 ^ 5 by norm_num, Nat.factorization_pow, Nat.prime_three.factorization]
    simp
  have v3p : ∑ p ∈ P, p.factorization 3 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3
    have := (hP p hp).2.1
    omega
  rw [hfacL, hfacR, v3A, v3B, v3C, v3D, v3p] at E3
  have S3 : ∑ p ∈ P, (p + 1).factorization 3 = 4 := by omega
  have ord : ∀ r : ℕ, 3 < r → (2^a+1).factorization r + (∑ p ∈ P, (p+1).factorization r) ≤
      if r ∈ P then 1 else 0 := by
    intro r gt
    have ea : (2 ^ (a+1)).factorization r = 0 := by
      simp [Nat.factorization_pow,Nat.prime_two.factorization,show r ≠ 2 by omega]
    have eb : (243 : ℕ).factorization r = 0 := by
      rw [show (243 : ℕ) = 3^5 by decide,Nat.factorization_pow,Nat.prime_three.factorization]
      simp [show r ≠ 3 by omega]
    have ep : (∑ p ∈ P, p.factorization r) = if r ∈ P then 1 else 0 := by
      calc
        _ = ∑ p ∈ P, if p = r then 1 else 0 := by
          refine sum_congr rfl fun p hp => ?_
          rw [(hP p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    have bal := hfacL r
    rw [E,hfacR,ea,eb,ep] at bal
    omega
  have mod := mod_nine hmod
  obtain ⟨q,pq,dq,mq⟩ := two_mod_three (show ((2^a+1)/3) % 3 = 2 by omega)
  have d : q ∣ 2^a+1 := dvd_trans dq (Nat.div_dvd_of_dvd (by omega))
  have gt : 3 < q := by
    have h := pq.two_le
    have ne : q ≠ 2 := by
      intro e
      have x := dvd_pow_self 2 (show a ≠ 0 by omega)
      rw [e] at d
      omega
    omega
  have pos := pq.factorization_pos_of_dvd hA d
  have mem : q ∈ P := by
    have := ord q gt
    split at this <;> omega
  refine ⟨q,mem,d,?_,?_⟩
  · rw [← add_sum_erase P _ mem] at S3
    have := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1 ≠ 0) (by omega)
    omega
  · intro r hr
    have t := ord r hr
    rw [← add_sum_erase P _ mem] at t
    by_cases e : r = q
    · subst r
      rw [if_pos mem] at t
      simp only [notMem_erase,if_false]
      omega
    · simp only [mem_erase,and_iff_right e]
      omega

private lemma norms {a q : ℕ} (ha : 2^80 < a)
    (prime : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p))
    (mem : q ∈ P) (large : 2^81 ≤ q) :
    (1 - (115 : ℚ) / 243) * (∏ p ∈ P.erase q, A p) < 1 ∧
    1 ≤ (1 + 1 / (M : ℚ)) * (1 - (115 : ℚ) / 243) * (∏ p ∈ P.erase q, A p) := by
  have den : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := prod_pos fun p h => by exact_mod_cast (prime p h).1.pos
  have factor : ∏ p ∈ P, A p = (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P, (p:ℚ)) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h : (0:ℚ) < p := by exact_mod_cast (prime _ hp).1.pos
    unfold A
    field_simp
  have ratio : (1 + 1 / (2:ℚ)^a) * (1 - (115 : ℚ) / 243) * (∏ p ∈ P, A p) = 1 := by
    have e := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at e
    rw [pow_succ] at e
    rw [factor]
    field_simp
    linarith
  let x := (1 - (115 : ℚ) / 243) * (∏ p ∈ P.erase q, A p)
  have xx : (1 + 1 / (2:ℚ)^a) * A q * x = 1 := by
    rw [← mul_prod_erase P A mem] at ratio
    unfold x
    refine Eq.trans ?_ ratio
    ac_rfl
  have pos : 0 < x := by
    refine mul_pos (by norm_num) (prod_pos (fun _ _ => ?_))
    unfold A
    positivity
  have up : 1 < (1 + 1 / (2:ℚ)^a) * A q := by
    have qq : 0 < q := by omega
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (show 0 < 1 / (2:ℚ)^a by positivity))
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have a0 : (4 * (M:ℚ)) ≤ (2:ℚ)^a := by
    exact_mod_cast (le_trans (by decide : 4*M ≤ 2^80) (Nat.pow_le_pow_right (by decide) (show 80 ≤ a by omega)))
  have q0 : (4 * (M:ℚ)) ≤ q := by exact_mod_cast le_trans (by decide : 4*M ≤ 2^81) large
  have hi : (1 + 1 / (2:ℚ)^a) * A q ≤ 1 + 1 / (M : ℚ) := by
    have m : 0 < M := by decide
    unfold A
    calc _ ≤ (1 + 1/(4*(M:ℚ))) * (1 + 1/(4*(M:ℚ))) := by gcongr
         _ ≤ _ := by norm_num [M]
  constructor
  · exact lt_of_lt_of_eq (by simpa using mul_lt_mul_of_pos_right up pos) xx
  · rw [mul_assoc]
    exact xx.ge.trans (mul_le_mul_of_nonneg_right hi pos.le)

private lemma startState {X : Finset ℕ}
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 3 < p)
    (ternary : (∑ p ∈ X, (p+1).factorization 3) ≤ 3)
    (ordinary : ∀ r, 3 < r → (∑ p ∈ X, (p+1).factorization r) ≤ if r ∈ X then 1 else 0)
    (small : (1 - (115 : ℚ) / 243) * (∏ p ∈ X, A p) < 1)
    (near : 1 ≤ (1 + 1 / (M : ℚ)) * (1 - (115 : ℚ) / 243) * (∏ p ∈ X, A p)) :
    State 3 [] 4 115 243 X := by
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (ordinary c gt).trans (by split <;> decide)
  constructor
  · exact le_rfl
  · exact ternary
  · simp
  · intro p hp
    obtain ⟨pp,gt⟩ := prime p hp
    exact ⟨pp,by omega,by omega⟩
  · intro p hp c pc dv
    by_cases le : c ≤ 3
    · have := pc.two_le
      omega
    have pos := pc.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dv
    have bound := single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · have choice := ordinary c (by omega)
      by_contra h
      rw [if_neg (by simpa using h)] at choice
      omega
    · intro h
      have := (pc.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp h
      have := one c (by omega)
      omega
  · intro p hp q hq c hc dp dq
    have pc : Nat.Prime c ∧ 3 < c := by
      rcases hc with h|h
      · obtain ⟨pr,gt⟩ := prime c h
        exact ⟨pr,by omega⟩
      · simp at h
    by_contra h
    have bound := one c pc.2
    rw [← add_sum_erase X _ hp] at bound
    have ge := single_le_sum (f := fun t : ℕ => (t+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hq⟩)
    have := pc.1.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
    have := pc.1.factorization_pos_of_dvd (by omega : q+1 ≠ 0) dq
    omega
  · decide
  · exact small
  · exact near

end SevenPrimes

open SevenPrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2.H1 := by
  intro a P _ ha hP E floor hmod
  obtain ⟨q,mem,dv,three,ordinary⟩ := reserve hP E hmod
  have large := floor q mem dv
  obtain ⟨small,near⟩ := norms ha hP E mem large
  have st := startState (fun p hp => ⟨(hP p (mem_of_mem_erase hp)).1,
    (hP p (mem_of_mem_erase hp)).2.1⟩) three ordinary small near
  have key := sound 15 [] st (fun p hp => (hP p (mem_of_mem_erase hp)).2.2) certificate
  simp only [List.toFinset_nil, union_empty] at key
  obtain ⟨t,ht,sub,low⟩ := key
  refine ⟨t,ht,sub.trans (erase_subset q P),?_⟩
  intro r hr le
  have ne : r ≠ q := by simp at ht; omega
  exact low r (mem_erase.mpr ⟨ne,hr⟩) le
