import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

/- Write b = 3x. Order the prime powers of x, leaving the last prime q
separate. Skip 13 when branching on factors of x. The successive least possible primes bound the product below
and the abundancy ratio above. Checking the surviving prefixes gives
six possible divisors of b, q ≤ 15000 and σ(b) mod (2b−σ(b)) ≥ 40.

For each of the six divisors m, subset sums of proper divisors cover
[40, ⌈m/2⌉]. Lift this through any prime multiplier p ≤ 15000 by reserving
a representative modulo p built from divisors of m not divisible by p.
Complementation now supplies the required interval with L = g = 40,
contradicting the lower bound on the excess. -/

open Finset
namespace OMA.Sparse11
private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r


-- The first prime at least t, stopping the table at 359.
private def floorP (t : ℕ) := if 359 < t then t else (if t ≤ 163 then (if t ≤ 73 then (if t ≤ 37 then (if t ≤ 19 then (if t ≤ 13 then (if t ≤ 11 then 11 else 13) else (if t ≤ 17 then 17 else 19)) else (if t ≤ 29 then (if t ≤ 23 then 23 else 29) else (if t ≤ 31 then 31 else 37))) else (if t ≤ 53 then (if t ≤ 43 then (if t ≤ 41 then 41 else 43) else (if t ≤ 47 then 47 else 53)) else (if t ≤ 61 then (if t ≤ 59 then 59 else 61) else (if t ≤ 67 then 67 else (if t ≤ 71 then 71 else 73))))) else (if t ≤ 109 then (if t ≤ 97 then (if t ≤ 83 then (if t ≤ 79 then 79 else 83) else (if t ≤ 89 then 89 else 97)) else (if t ≤ 103 then (if t ≤ 101 then 101 else 103) else (if t ≤ 107 then 107 else 109))) else (if t ≤ 137 then (if t ≤ 127 then (if t ≤ 113 then 113 else 127) else (if t ≤ 131 then 131 else 137)) else (if t ≤ 149 then (if t ≤ 139 then 139 else 149) else (if t ≤ 151 then 151 else (if t ≤ 157 then 157 else 163)))))) else (if t ≤ 257 then (if t ≤ 199 then (if t ≤ 181 then (if t ≤ 173 then (if t ≤ 167 then 167 else 173) else (if t ≤ 179 then 179 else 181)) else (if t ≤ 193 then (if t ≤ 191 then 191 else 193) else (if t ≤ 197 then 197 else 199))) else (if t ≤ 229 then (if t ≤ 223 then (if t ≤ 211 then 211 else 223) else (if t ≤ 227 then 227 else 229)) else (if t ≤ 239 then (if t ≤ 233 then 233 else 239) else (if t ≤ 241 then 241 else (if t ≤ 251 then 251 else 257))))) else (if t ≤ 307 then (if t ≤ 277 then (if t ≤ 269 then (if t ≤ 263 then 263 else 269) else (if t ≤ 271 then 271 else 277)) else (if t ≤ 283 then (if t ≤ 281 then 281 else 283) else (if t ≤ 293 then 293 else 307))) else (if t ≤ 331 then (if t ≤ 313 then (if t ≤ 311 then 311 else 313) else (if t ≤ 317 then 317 else 331)) else (if t ≤ 347 then (if t ≤ 337 then 337 else 347) else (if t ≤ 349 then 349 else (if t ≤ 353 then 353 else 359)))))))

private def numer : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,t => floorP t * numer n (floorP t+1)
private def denom : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,t => (floorP t-1) * denom n (floorP t+1)

private def prune (m g n t : ℕ) :=
  let a := numer n t
  10^21 ≤ m*a ∨ g*a ≤ 2*m*denom n t

private instance (m g n t : ℕ) : Decidable (prune m g n t) := by unfold prune; dsimp; infer_instance

private def core (m : ℕ) := 7109553 ∣ m ∨ 7599867 ∣ m ∨ 9070809 ∣ m ∨ 9582441 ∣ m ∨ 11599797 ∣ m ∨ 12964479 ∣ m
private instance (m : ℕ) : Decidable (core m) := by unfold core; infer_instance

private def terminal (m g : ℕ) := core m ∧ 40 ≤ g%(2*m-g) ∧
  (10^21 ≤ m*15000 ∨ g ≤ (2*m-g)*15000)
private instance (m g : ℕ) : Decidable (terminal m g) := by unfold terminal; infer_instance

private def cap (m p a : ℕ) :=
  if 10^21 ≤ m*p*a then 1 else if 10^21 ≤ m*p^2*a then 2 else 10

private def sweep (F : ℕ → ℕ → ℕ → Bool) (m g n : ℕ) : ℕ → ℕ → Bool
  | 0,t => decide (prune m g n t)
  | k+1,t => decide (prune m g n t) ||
    let p := floorP t
    let d := cap m p (numer n t)
    (decide (p=13) || (decide (10^21 ≤ m*p^d*numer n t) &&
      ((List.range d).all fun a => F (m*p^(a+1)) (g*geom p (a+1)) (p+1)))) &&
      sweep F m g n k (p+1)

private def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,m,g,t => decide (2*m ≤ g) || decide (prune m g 1 t) || decide (terminal m g)
  | n+1,m,g,t => decide (2*m ≤ g) || sweep (search n) m g (n+2) 90 t

set_option maxRecDepth 12288 in
private theorem tested : ∀ k ∈ Icc 7 12, search k 3 4 11 = true := by decide +kernel

private theorem geom_le {p c : ℕ} (cp : c ≤ p) (cp0 : 1 ≤ c) (i : ℕ) :
    geom p i * (c-1) ≤ p^i*c := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, add_mul]
    have h : geom p i * (c-1) ≤ p^(i+1) := ih.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ cp)
    calc
      _ ≤ p^(i+1)*1 + p^(i+1)*(c-1) := Nat.add_le_add_right (by simpa using h) _
      _ = p^(i+1)*c := by rw [← mul_add, show 1+(c-1)=c by omega]
private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

private theorem floor_bounds {t p : ℕ} (lo : 11 ≤ t) (le : t ≤ p) (hp : p.Prime) :
    t ≤ floorP t ∧ floorP t ≤ p := by
  by_cases high : 359 < t
  · rw [floorP,if_pos high]
    exact ⟨le_rfl,le⟩
  have facts : ∀ i ∈ Icc 11 359, i ≤ floorP i ∧ floorP i ≤ 359 ∧
      ∀ j ∈ Ico i (floorP i), ¬Nat.Prime j := by decide +kernel
  obtain ⟨a,_,c⟩ := facts t (mem_Icc.mpr ⟨lo,by omega⟩)
  exact ⟨a,le_of_not_gt (fun h => c p (mem_Ico.mpr ⟨le,h⟩) hp)⟩

private theorem floor_ge {t : ℕ} (lo : 11 ≤ t) : t ≤ floorP t := by
  by_cases high : 359 < t
  · rw [floorP,if_pos high]
  exact (show ∀ i ∈ Icc 11 359, i ≤ floorP i by decide +kernel) t (mem_Icc.mpr ⟨lo,by omega⟩)

private theorem denom_pos {t : ℕ} (lo : 11 ≤ t) (n : ℕ) : 0 < denom n t := by
  induction n generalizing t with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have := floor_ge lo
    rw [denom]
    exact Nat.mul_pos (by omega) (ih (by omega))

private theorem num_mono {t i j : ℕ} (lo : 11 ≤ t) (le : i ≤ j) : numer i t ≤ numer j t := by
  induction j generalizing t i with
  | zero => rw [Nat.eq_zero_of_le_zero le]
  | succ j ih =>
    have := floor_ge lo
    rw [numer]
    cases i with
    | succ i => rw [numer]; exact Nat.mul_le_mul_left _ (ih (by omega) (by omega))
    | zero =>
      have hh : 1 ≤ numer j (floorP t+1) := ih (i:=0) (by omega) (by omega)
      exact le_trans hh (Nat.le_mul_of_pos_left _ (by omega))

private inductive Chain (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | endAt {t} : t ≤ q → Chain q t 0 1 1
  | step {t k x s p} (a : ℕ) : p.Prime → p ≠ 13 → t ≤ p → Chain q (p+1) k x s →
      Chain q t (k+1) (p^(a+1)*x) (geom p (a+1)*s)

private theorem chain_bound {q t k x s c : ℕ} (hq : q.Prime) (C : Chain q t k x s)
    (lo : 11 ≤ c) (ct : c ≤ t) :
    numer (k+1) c ≤ x*q ∧ s*(q+1)*denom (k+1) c ≤ x*q*numer (k+1) c := by
  induction C generalizing c with
  | @endAt t le =>
    obtain ⟨l,u⟩ := floor_bounds lo (ct.trans le) hq
    have h := geom_le u (by omega) 1
    rw [geom,geom,pow_one,add_comm 1 q] at h
    simp only [numer,denom,mul_one,one_mul]
    exact ⟨u,h⟩
  | @step t k x s p a hp _ le tail ih =>
    obtain ⟨l,u⟩ := floor_bounds lo (ct.trans le) hp
    obtain ⟨low,ratio⟩ := ih (c:=floorP c+1) (by omega) (by omega)
    have lower : floorP c ≤ p^(a+1) := le_trans u (first_power hp)
    rw [numer,denom,mul_assoc _ x q,mul_assoc _ s (q+1)]
    exact ⟨Nat.mul_le_mul lower low,mul_bound (geom_le u (by omega) _) ratio⟩

private theorem chain_size {q t k x s : ℕ} (C : Chain q t k x s) : 0 < x ∧ x ≤ s := by
  induction C with
  | endAt => exact ⟨by decide,le_rfl⟩
  | @step t k x s p a hp _ _ _ ih =>
    exact ⟨Nat.mul_pos (pow_pos hp.pos _) ih.1, Nat.mul_le_mul (by rw [geom]; omega) ih.2⟩

private theorem no_prune {q t k x s m g : ℕ} (hq : q.Prime) (C : Chain q t k x s)
    (lo : 11 ≤ t) (lim : m*x*q < 10^21) (ab : 2*(m*x*q) < g*s*(q+1)) :
    ¬ prune m g (k+1) t := by
  obtain ⟨lw,ub⟩ := chain_bound hq C lo le_rfl
  rw [mul_assoc m x q] at lim ab
  rw [mul_assoc g s (q+1)] at ab
  rintro (bad|bad)
  · exact lim.not_ge (bad.trans (Nat.mul_le_mul_left m lw))
  apply ab.not_ge
  apply Nat.le_of_mul_le_mul_right _ (denom_pos lo (k+1))
  calc
    _ = g * (s*(q+1)*denom (k+1) t) := by rw [mul_assoc]
    _ ≤ g * (x*q*numer (k+1) t) := Nat.mul_le_mul_left _ ub
    _ = g*numer (k+1) t * (x*q) := by rw [mul_comm (x*q),mul_assoc]
    _ ≤ 2*m*denom (k+1) t * (x*q) := Nat.mul_le_mul_right _ bad
    _ = _ := by rw [mul_comm (2*m*_), ← mul_assoc, mul_comm (x*q),mul_assoc 2 m]

private theorem sweep_ok {q x s m g p k t : ℕ} {F : ℕ → ℕ → ℕ → Bool}
    (a j : ℕ) (hq : q.Prime) (hp : p.Prime) (ne : p ≠ 13) (tail : Chain q (p+1) k x s)
    (lo : 11 ≤ t) (le : t ≤ p)
    (lim : m*(p^(a+1)*x)*q < 10^21) (ab : 2*(m*(p^(a+1)*x)*q) < g*(geom p (a+1)*s)*(q+1))
    (good : sweep F m g (k+2) j t = true) : F (m*p^(a+1)) (g*geom p (a+1)) (p+1) = true := by
  induction j generalizing t with
  | zero =>
    simp only [sweep,decide_eq_true_eq] at good
    exact False.elim (no_prune hq (.step a hp ne le tail) lo lim ab good)
  | succ j ih =>
    simp only [sweep,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at good
    obtain ⟨data,next⟩ := good.resolve_left (no_prune hq (.step a hp ne le tail) lo lim ab)
    obtain ⟨lw,up⟩ := floor_bounds lo le hp
    rcases up.eq_or_lt with eq|lt
    · rw [eq] at data
      obtain ⟨size,ok⟩ := data.resolve_left ne
      apply ok a (List.mem_range.mpr ?_)
      by_contra! large
      obtain ⟨lower,_⟩ := chain_bound hq tail (by omega : 11 ≤ p+1) le_rfl
      let d := cap m p (numer (k+2) t)
      change 10^21 ≤ m*p^d*numer (k+2) t at size
      rw [numer,eq] at size
      apply lim.not_ge
      apply le_trans size
      calc
        _ = m * (p^(d+1)*numer (k+1) (p+1)) := by
          rw [pow_succ]; ring
        _ ≤ m * (p^(a+1)*(x*q)) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega)) lower)
        _ = _ := by ring
    · exact ih (by omega) lt next

private theorem search_ok {q t k x s m g : ℕ} (hq : q.Prime) (C : Chain q t k x s)
    (lo : 11 ≤ t) (lim : m*x*q < 10^21) (ab : 2*(m*x*q) < g*s*(q+1))
    (df : g*s < 2*(m*x)) (good : search k m g t = true) : terminal (m*x) (g*s) := by
  induction C generalizing m g with
  | @endAt t le =>
    have np := no_prune hq (.endAt le) lo lim ab
    simp only [search,Bool.or_eq_true,decide_eq_true_eq] at good
    rw [mul_one,mul_one] at df ⊢
    exact good.resolve_left (not_or.mpr ⟨df.not_ge,np⟩)
  | @step t k x s p a hp ne le tail ih =>
    have pre : g < 2*m := by
      obtain ⟨_,le'⟩ := chain_size (.step a hp ne le tail)
      by_contra! h
      rw [← mul_assoc 2 m] at df
      exact df.not_ge (Nat.mul_le_mul h le')
    simp only [search,Bool.or_eq_true,decide_eq_true_eq] at good
    have nxt := sweep_ok a 90 hq hp ne tail lo le lim ab (good.resolve_left pre.not_ge)
    rw [← mul_assoc m,← mul_assoc g] at df ab ⊢
    rw [← mul_assoc m] at lim
    exact ih (by omega) lim ab df nxt

private theorem certificate_ok {q k x s : ℕ} (hq : q.Prime) (C : Chain q 11 k x s)
    (lim : 3*x*q < 10^21) (ab : 2*(3*x*q) < 4*s*(q+1))
    (df : 4*s < 2*(3*x)) : terminal (3*x) (4*s) := by
  have lo : 7 ≤ k := by
    by_contra! bad
    have small : ∀ i ∈ range 7, 4*numer (i+1) 11 ≤ 2*3*denom (i+1) 11 := by decide +kernel
    exact no_prune hq C le_rfl lim ab (.inr (small k (mem_range.mpr bad)))
  have hi : k ≤ 12 := by
    by_contra! bad
    have lm := (chain_bound hq C le_rfl le_rfl).1
    rw [mul_assoc] at lim
    exact lim.not_ge ((by decide +kernel : 10^21 ≤ 3*numer 14 11).trans
      (Nat.mul_le_mul_left _ ((num_mono le_rfl (by omega : 14 ≤ k+1)).trans lm)))
  exact search_ok hq C le_rfl lim ab df (tested k (mem_Icc.mpr ⟨lo,hi⟩))

-- Realize the sorted prime factors as a chain, recording the actual divisor sum.
private def value (e : ℕ → ℕ) (l : List ℕ) := (l.map fun p => p^e p).prod

private theorem cop_value {e : ℕ → ℕ} {p : ℕ} {l : List ℕ} (hp : p.Prime)
    (hl : ∀ r ∈ l, r.Prime ∧ p < r) : p.Coprime (value e l) := by
  induction l with
  | nil => simp [value]
  | cons r l ih =>
    obtain ⟨hr,lt⟩ := hl r (by simp)
    have co := hp.coprime_iff_not_dvd.mpr (fun h => lt.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h))
    exact (co.pow_right _).mul_right (ih fun t h => hl t (List.mem_cons_of_mem r h))

private theorem get_chain {q t : ℕ} {e : ℕ → ℕ} {l : List ℕ} (tq : t ≤ q) (no : 13 ∉ l)
    (ord : l.Pairwise (· < ·)) (hl : ∀ r ∈ l, r.Prime ∧ 0 < e r ∧ t ≤ r ∧ r < q) :
    Chain q t l.length (value e l) (∑ x ∈ (value e l).divisors, x) := by
  induction l generalizing t with
  | nil => simpa [value] using (Chain.endAt tq)
  | cons r l ih =>
    obtain ⟨hr,er,le,lt⟩ := hl r (by simp)
    obtain ⟨rl,ol⟩ := List.pairwise_cons.mp ord
    have ht : ∀ p ∈ l, p.Prime ∧ 0 < e p ∧ r+1 ≤ p ∧ p < q := by
      intro p h
      obtain ⟨pr,a,_,b⟩ := hl p (List.mem_cons_of_mem r h)
      exact ⟨pr,a,rl p h,b⟩
    have cop : r.Coprime (value e l) := cop_value hr (fun p h => ⟨(ht p h).1,rl p h⟩)
    rw [List.length_cons,show value e (r::l) = r^e r*value e l by rfl,
      (cop.pow_left _).sum_divisors_mul,geom_eq hr,show e r=e r-1+1 by omega]
    exact .step _ hr (by intro h; apply no; simp [h]) le (ih lt (fun h => no (List.mem_cons_of_mem _ h)) ol ht)

private theorem decompose {b q : ℕ} (f3 : b.factorization 3 ≤ 1) (h5 : ¬5 ∣ b)
    (h7 : ¬7 ∣ b) (h11 : 11 ∣ b) (h13 : ¬13 ∣ b) (bb : 1 < b) (hq : q.Prime)
    (order : ∀ p ∈ b.primeFactors, p < q) (odd : Odd (b*q)) (dv : 3 ∣ b*q) :
    ∃ k x s, Chain q 11 k x s ∧ b=3*x ∧ (∑ d ∈ b.divisors, d) = 4*s := by
  have bp : 0 < b := by omega
  have q11 := order 11 (Nat.mem_primeFactors.mpr ⟨by decide,h11,bp.ne'⟩)
  have h3 : 3 ∣ b := ((by decide : Nat.Prime 3).dvd_mul.mp dv).resolve_right
    (fun h => (by omega : 3 < q).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h))
  have f3' : b.factorization 3 = 1 := le_antisymm f3
    ((by decide : Nat.Prime 3).dvd_iff_one_le_factorization bp.ne' |>.mp h3)
  let L := b.primeFactors.sort (· ≤ ·)
  have ord : L.Pairwise (· < ·) := b.primeFactors.sortedLT_sort.pairwise
  have prod : b = (L.map fun i => i^b.factorization i).prod := by
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
    exact Nat.prod_primeFactors_pow_factorization bp.ne'
  have hi : ∀ i ∈ L, i.Prime ∧ 0 < b.factorization i ∧ (i=3 ∨ 11 ≤ i) ∧ i < q := by
    intro i h
    have mem : i ∈ b.primeFactors := (Finset.mem_sort _).mp h
    obtain ⟨hp,di,_⟩ := Nat.mem_primeFactors.mp mem
    refine ⟨hp,(hp.dvd_iff_one_le_factorization bp.ne').mp di,?_,order _ mem⟩
    by_cases big : 11 ≤ i
    · exact .inr big
    have small : ∀ p ∈ range 11, Nat.Prime p → p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by decide
    rcases small i (mem_range.mpr (by omega)) hp with rfl|rfl|rfl|rfl
    · exact False.elim (odd.not_two_dvd_nat (dvd_mul_of_dvd_left di q))
    · exact .inl rfl
    · exact False.elim (h5 di)
    · exact False.elim (h7 di)
  have l3 : 3 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h3,bp.ne'⟩)
  obtain ⟨x,xs,hs⟩ := List.exists_cons_of_ne_nil (by intro h; simp [h] at l3 : L ≠ [])
  rw [hs] at ord hi prod l3
  have first3 : x=3 := by
    have le : x ≤ 3 := (List.mem_cons.mp l3).elim (fun e => e.ge)
      (fun t => ((List.pairwise_cons.mp ord).1 _ t).le)
    have hx := (hi x (by simp)).2.2.1
    omega
  subst x
  obtain ⟨gt,ord⟩ := List.pairwise_cons.mp ord
  have ht : ∀ p ∈ xs, p.Prime ∧ 0 < b.factorization p ∧ 11 ≤ p ∧ p < q := by
    intro p h
    obtain ⟨hp,fp,lo,lt⟩ := hi p (List.mem_cons_of_mem 3 h)
    exact ⟨hp,fp,lo.resolve_left (gt p h).ne',lt⟩
  have cop : Nat.Coprime 3 (value b.factorization xs) :=
    cop_value (by decide) (fun p h => ⟨(ht p h).1,gt p h⟩)
  rw [List.map_cons,List.prod_cons,f3',pow_one] at prod
  have no : 13 ∉ xs := by
    intro h
    apply h13
    exact ((by decide : Nat.Prime 13).dvd_iff_one_le_factorization bp.ne').mpr (ht 13 h).2.1
  refine ⟨_,_,_,get_chain q11.le no ord ht,prod,?_⟩
  have sb := cop.sum_divisors_mul
  rw [← show b=3*value b.factorization xs from prod] at sb
  have t := geom_eq (by decide : Nat.Prime 3) 1
  rw [pow_one] at t
  rw [sb,t]; rfl

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem result {b q s : ℕ} {E : ℤ} (df : s < 2*b)
    (lt : b*q < 10^21) (pos : 0 < E) (eq : ((s*(q+1):ℕ) : ℤ) = 2*((b*q:ℕ):ℤ)+E)
    (ok : terminal b s) : core b ∧ 40 ≤ E ∧ q ≤ 15000 := by
  obtain ⟨c,rem,cap⟩ := ok
  have aux : (2*b-s)*q + E.toNat = s := by
    rw [Nat.sub_mul]
    have le := Nat.mul_le_mul_right q df.le
    rw [mul_assoc 2 b] at le ⊢
    rw [mul_add,mul_one] at eq
    omega
  have r : s%(2*b-s) ≤ E.toNat := by
    conv_lhs => lhs; rw [← aux]
    rw [add_comm,Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _
  refine ⟨c,by omega,?_⟩
  rcases cap with cap|cap
  · by_contra! big
    exact lt.not_ge (cap.trans (Nat.mul_le_mul_left _ big.le))
  · exact Nat.le_of_mul_le_mul_left (by omega : (2*b-s)*q ≤ (2*b-s)*15000) (by omega)

-- A bounded subset-sum certificate, extended by large individual divisors.
private def allowed (z : ℕ) := 40 ≤ z
private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 39 < z) : allowed z := h

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def grow (m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+39 ≤ n) && grow m t (n+d) d L

private theorem enlarge {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers S n) (h : grow m t n last L = true) : Covers m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (large (by omega))
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def Scaled (m : ℕ) := ∃ n : ℕ, m ≤ 2*n ∧ Covers m.properDivisors n

private theorem start {m k n last : ℕ} {L D : List ℕ} (nd : L.Nodup)
    (h : ∀ d ∈ L, d ∣ m ∧ d < m ∧ d ≤ last)
    (ok : ∀ z ∈ range (k+1), allowed z → possible L z = true)
    (cert : grow m n k last D = true) (le : m ≤ 2*n) : Scaled m := by
  have init : Covers L.toFinset k := fun z hz s => possible_sound nd (ok z (mem_range.mpr (by omega)) s)
  refine ⟨n,le,enlarge ?_ ?_ init cert⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

private def Base (m : ℕ) := m=7109553 ∨ m=7599867 ∨ m=9070809 ∨ m=9582441 ∨ m=11599797 ∨ m=12964479

private theorem seed {m : ℕ} (h : Base m) : Scaled m := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact start (k:=96) (n:=3554777) (last:=33) (L:=[1, 3, 11, 17, 19, 23, 29, 33])
      (D:=[57, 87, 187, 323, 667, 1311, 2001, 4301, 7429, 16269, 28101, 38019, 81719, 139403, 215441, 245157, 309111, 374187, 418209, 646323, 2369851]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=98) (n:=3799934) (last:=33) (L:=[1, 3, 11, 17, 19, 23, 31, 33])
      (D:=[57, 93, 209, 391, 759, 1311, 2139, 4807, 7843, 17391, 30039, 40641, 81719, 149017, 230299, 245157, 330429, 399993, 447051, 690897, 2533289]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=104) (n:=4535405) (last:=37) (L:=[1, 3, 11, 17, 19, 23, 33, 37])
      (D:=[57, 111, 209, 437, 851, 1311, 2553, 4807, 9361, 16169, 35853, 48507, 81719, 177859, 245157, 274873, 394383, 477411, 533577, 824619, 3023603]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=104) (n:=4791221) (last:=33) (L:=[1, 3, 11, 17, 19, 29, 31, 33])
      (D:=[57, 93, 209, 341, 627, 1023, 1767, 3553, 6479, 10659, 19437, 30039, 51243, 110143, 187891, 290377, 309111, 330429, 504339, 563673, 871131, 3194147]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=108) (n:=5799899) (last:=33) (L:=[1, 3, 11, 17, 23, 29, 31, 33])
      (D:=[69, 93, 187, 391, 759, 1479, 2697, 5423, 9889, 20677, 36363, 62031, 133331, 227447, 351509, 374187, 399993, 504339, 682341, 1054527, 3866599]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=110) (n:=6482240) (last:=33) (L:=[1, 3, 11, 19, 23, 29, 31, 33])
      (D:=[69, 93, 209, 437, 759, 1311, 2697, 4807, 9889, 19437, 38019, 62031, 139403, 187891, 227447, 392863, 418209, 447051, 563673, 682341, 1178589, 4321493]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

-- For primes in a seed, reserve the divisors avoiding this prime.
private def bank (m p : ℕ) : List ℕ :=
  let L : List ℕ := if m=7109553 then [1, 3, 11, 17, 19, 23, 29, 33, 51, 57, 69, 87]
    else if m=7599867 then [1, 3, 11, 17, 19, 23, 31, 33, 51, 57, 69, 93]
    else if m=9070809 then [1, 3, 11, 17, 19, 23, 33, 37, 51, 57, 69, 111]
    else if m=9582441 then [1, 3, 11, 17, 19, 29, 31, 33, 51, 57, 87, 93]
    else if m=11599797 then [1, 3, 11, 17, 23, 29, 31, 33, 51, 69, 87, 93]
    else [1, 3, 11, 19, 23, 29, 31, 33, 57, 69, 87, 93]
  L.filter (fun d => decide (¬p ∣ d))

private def bankOK (m : ℕ) := ∀ p ∈ range 38, Nat.Prime p → p ∣ m →
  (bank m p).Nodup ∧ (∀ d ∈ bank m p, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧
  ∀ r ∈ range p, ∃ j ∈ range 5, possible (bank m p) (r+j*p) = true

private instance (m : ℕ) : Decidable (bankOK m) := by unfold bankOK; infer_instance

private theorem bank_ok {m : ℕ} (hm : Base m) : bankOK m := by
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem small {m p : ℕ} (hm : Base m) (hp : p.Prime) (d : p ∣ m) : p ≤ 37 := by
  have h : p ∣ 3*11*17*19*23*29*31*37 := d.trans (by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  simp only [hp.dvd_mul] at h
  rcases h with (((((((a|a)|a)|a)|a)|a)|a)|a) <;> have := Nat.le_of_dvd (by decide) a <;> omega

private theorem base_lb {m : ℕ} (hm : Base m) : 7109553 ≤ m := by unfold Base at hm; omega

private theorem reserve {m p r : ℕ} (hm : Base m) (hp : p.Prime) (ub : p ≤ 15000) (hr : r < p) :
    ∃ j : ℕ, j ≤ 40 ∧ ∃ T ⊆ m.properDivisors, (∀ d ∈ T, ¬ p ∣ d) ∧ ∑ d ∈ T, d = r+j*p := by
  by_cases h : p ∣ m
  · obtain ⟨nd,facts,sh⟩ := bank_ok hm p (mem_range.mpr (Nat.lt_succ_of_le (small hm hp h))) hp h
    obtain ⟨v,hv,c⟩ := sh r (mem_range.mpr hr)
    obtain ⟨T,hT,eT⟩ := possible_sound nd c
    refine ⟨v,by have := mem_range.mp hv; omega,T,?_,?_,eT⟩
    · intro d hd
      obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
      exact Nat.mem_properDivisors.mpr ⟨a,b⟩
    · exact fun d hd => (facts d (List.mem_toFinset.mp (hT hd))).2.2
  · obtain ⟨n,le,c⟩ := seed hm
    have := base_lb hm
    obtain ⟨T,hT,eT⟩ := c (r+40*p) (by omega) (by unfold allowed; omega)
    exact ⟨40,le_rfl,T,hT,fun d hd dv => h (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1),eT⟩

private theorem lift {A m p : ℕ} (hm : Base m) (dv : m ∣ A) (np : 0 < A)
    (sc : Scaled A) (hp : p.Prime) (ub : p ≤ 15000) : Scaled (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 2]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  obtain ⟨v,vb,T,hT,rsv,eT⟩ := reserve hm hp ub (Nat.mod_lt z pp)
  have lb := (base_lb hm).trans (Nat.le_of_dvd np dv)
  have yl : 80 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) (by unfold y allowed; omega)
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem all_lifts {b m : ℕ} (hm : Base m) (dv : m ∣ b) (bp : 0 < b)
    (ub : ∀ p : ℕ, p.Prime → p ∣ b → p ≤ 15000) : Scaled b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    obtain ⟨k,rfl⟩ := dv
    by_cases h : k=1
    · simpa [h] using seed hm
    obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd h
    have pe := ub p hp (dvd_mul_of_dvd_right (show p ∣ k from ⟨r,hr⟩) m)
    rw [hr,mul_comm p r,← mul_assoc] at bp ub ih ⊢
    have rp : 0 < m*r := Nat.pos_of_mul_pos_right bp
    have ml := lt_mul_of_one_lt_right rp hp.one_lt
    exact lift hm (dvd_mul_right ..) rp (ih _ ml (dvd_mul_right ..) rp
      fun t ht td => ub t ht (dvd_mul_of_dvd_left td p)) hp pe

private theorem coverage {b : ℕ} (h : core b) (bp : 0 < b)
    (ub : ∀ p : ℕ, p.Prime → p ∣ b → p ≤ 15000) : 7109553 ≤ b ∧ Scaled b := by
  have ex : ∃ m : ℕ, Base m ∧ m ∣ b := by
    unfold core at h
    rcases h with h|h|h|h|h|h <;> exact ⟨_,by unfold Base; omega, h⟩
  obtain ⟨m,hm,dv⟩ := ex
  exact ⟨(base_lb hm).trans (Nat.le_of_dvd bp dv),all_lifts hm dv bp ub⟩

private def sig (m : ℕ) := ∑ x ∈ m.properDivisors, x
private def intRep (m : ℕ) (z : ℤ) := ∃ T ⊆ m.properDivisors, (∑ x ∈ T, (x : ℤ)) = z

private theorem reflect {m : ℕ} (lb : 7109553 ≤ m) (sc : Scaled m) (df : sig m + 2 ≤ m) :
    33048 ≤ sig m ∧ ∀ z : ℤ, 40 ≤ z → z ≤ (sig m : ℤ)-40 → intRep m z := by
  obtain ⟨n,half,cov⟩ := sc
  constructor
  · obtain ⟨T,hT,eT⟩ := cov n le_rfl (by unfold allowed; omega)
    have h : (∑ d ∈ T, d) ≤ sig m := sum_le_sum_of_subset hT
    omega
  intro z lo hi
  by_cases hz : z.toNat ≤ n
  · obtain ⟨T,hT,eT⟩ := cov z.toNat hz (by unfold allowed; omega)
    refine ⟨T,hT,?_⟩
    rw [← Nat.cast_sum,eT]; omega
  obtain ⟨T,hT,eT⟩ := cov (sig m-z.toNat) (by omega) (by unfold allowed; omega)
  refine ⟨m.properDivisors \ T,sdiff_subset,?_⟩
  have e := sum_sdiff (f := fun x => x) hT
  change (∑ x ∈ m.properDivisors \ T, x) + ∑ x ∈ T, x = sig m at e
  rw [← Nat.cast_sum]; omega

private theorem finish {b q : ℕ} (f3 : b.factorization 3 ≤ 1) (h5 : ¬5 ∣ b)
    (h7 : ¬7 ∣ b) (h11 : 11 ∣ b) (h13 : ¬13 ∣ b) (bb : 1 < b) (hq : q.Prime) (cop : b.Coprime q)
    (order : ∀ p ∈ b.primeFactors, p < q) (lt : b*q < 10^21) (odd : Odd (b*q))
    (hd : ∀ d ∈ (b*q).properDivisors, d.Deficient) (dv : 3 ∣ b*q) {E G : ℤ}
    (eq : (ArithmeticFunction.sigma 1 (b*q) : ℤ) = 2*((b*q : ℕ) : ℤ)+E) (pos : 0 < E)
    (cond : ∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ (sig b : ℤ) →
      2 ≤ (b : ℤ)-sig b →
      (∀ y : ℤ, L ≤ y → y ≤ (sig b : ℤ)-L → intRep b y) →
      (∀ k : ℤ, 0 ≤ k → k < sig b → ∃ i : ℤ, intRep b i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) : False := by
  have bp : 0 < b := by omega
  obtain ⟨k,x,s,C,bx,sb⟩ := decompose f3 h5 h7 h11 h13 bb hq order odd dv
  have sq : ∑ d ∈ q.divisors, d = q+1 := by
    have gg := geom_eq hq 1
    rw [pow_one] at gg
    rw [gg,geom,geom,zero_add,pow_one,add_comm]
  rw [ArithmeticFunction.sigma_one_apply,cop.sum_divisors_mul,sb,sq] at eq
  have df : 4*s < 2*b := by
    rw [← sb]
    exact sigma_lt hd (dvd_mul_right ..) (lt_mul_of_one_lt_right bp hq.one_lt)
  have ab : 2*(b*q) < 4*s*(q+1) := by omega
  have ok : terminal b (4*s) := by
    rw [bx] at lt df ab ⊢
    exact certificate_ok hq C lt ab df
  obtain ⟨base,lo,ub⟩ := result df lt pos eq ok
  obtain ⟨lb,sc⟩ := coverage base bp fun p hp d =>
    (order p (Nat.mem_primeFactors.mpr ⟨hp,d,bp.ne'⟩)).le.trans ub
  have gap : sig b + 2 ≤ b := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at sb
    unfold sig
    omega
  obtain ⟨size,mid⟩ := reflect lb sc gap
  apply lo.not_gt
  refine (cond 40 40 (by decide) (by decide) (by omega) (by omega) mid ?_).1
  intro r rl ru
  by_cases a : r < 40
  · exact ⟨0,⟨∅,empty_subset _,by simp⟩,by omega,rl⟩
  by_cases h : r ≤ (sig b : ℤ)-40
  · exact ⟨r,mid r (by omega) h,by omega,le_rfl⟩
  · exact ⟨(sig b : ℤ)-40,mid _ (by omega) le_rfl,by omega,by omega⟩

end OMA.Sparse11

open OMA.Sparse11

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro b q f3 h5 h7 h11 h13 bb hq _ cop order n lt odd _ hd dv _ E P R G _ _ pos cond
  exfalso
  refine finish (E:=E) (G:=G) f3 h5 h7 h11 h13 bb hq cop order lt odd hd dv ?_ pos ?_
  · unfold E n
    omega
  · unfold P at cond
    rw [← Nat.cast_sum] at cond
    exact cond

