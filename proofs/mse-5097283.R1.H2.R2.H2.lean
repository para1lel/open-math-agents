import OMAReductions.R_mse_5097283_R1_H2_R2

-- Credit: @para1lel

namespace OMA.MahlerGap

/-- The integer `m` is strictly above the scaled power and within its exceptional window. -/
def Hit (n m : ℕ) : Prop :=
  3^(n+1) < 2^n*m ∧ 4^n*m < 3^(n+1)*2^n + 3^n

/-- The one-sided modular inequality in the formal statement. -/
def Safe (n : ℕ) : Prop := 3^(n+1) % 2^n * 2^n + 3^n ≤ 4^n

private theorem witness_aux {A B C m : ℕ} (hB : 0 < B) (hC : C ≤ B*B)
    (lo : A < B*m) (hi : B*B*m < A*B+C) : m = A/B+1 := by
  have h₀ : A/B < m := (Nat.div_lt_iff_lt_mul hB).2 (by simpa [Nat.mul_comm] using lo)
  by_contra! h
  have hm : A/B+2 ≤ m := by omega
  have h₁ : A < (A/B+1)*B := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ A hB
  have h₂ := Nat.mul_le_mul_left (B*B) hm
  nlinarith only [h₂,hC,Nat.mul_lt_mul_of_pos_right h₁ hB,hi]

theorem witness_eq {n m : ℕ} (h : Hit n m) : m = 3^(n+1)/2^n+1 := by
  have sq : 4^n = 2^n*2^n := by rw [← mul_pow]; norm_num
  exact witness_aux (by positivity) (sq ▸ Nat.pow_le_pow_left (by decide : 3 ≤ 4) n) h.1 (sq ▸ h.2)

theorem not_safe_iff (n : ℕ) : ¬ Safe n ↔ ∃ m, Hit n m := by
  let A := 3^(n+1); let B := 2^n; let C := 3^n
  have hB : 0 < B := by dsimp [B]; positivity
  have sq : 4^n = B*B := by dsimp [B]; rw [← mul_pow]; norm_num
  have eq : A%B + B*(A/B) = A := Nat.mod_add_div _ _
  have scale := congrArg (fun x : ℕ => x*B) eq
  change ¬ (A%B*B+C ≤ 4^n) ↔ ∃ m, Hit n m
  rw [sq, not_le]
  constructor
  · intro h
    refine ⟨A/B+1, ?_, ?_⟩
    · exact Nat.div_lt_iff_lt_mul hB |>.mp (Nat.lt_succ_self (A/B)) |>.trans_eq (Nat.mul_comm _ _)
    · change 4^n*(A/B+1) < A*B+C
      rw [sq]; nlinarith only [h,scale]
  · rintro ⟨m,hm⟩
    have hv : m = A/B+1 := witness_eq hm
    have high : B*B*m < A*B+C := sq ▸ hm.2
    rw [hv] at high; nlinarith only [high,scale]

end OMA.MahlerGap

namespace OMA.MahlerGap

/-- Along one integer approximation, each forward step doubles the relative error. -/
theorem ray {n m t l : ℕ} (he : 2^t*l = 3^t*m) : Hit (n+t) l ↔
    3^(n+1) < 2^n*m ∧ 2^t*(4^n*m) < 2^t*(3^(n+1)*2^n)+3^n := by
  have eq₁ : 2^(n+t)*l = 3^t*(2^n*m) := by rw [pow_add]; linear_combination (2^n)*he
  have eq₂ : 4^(n+t)*l = 3^t*(2^t*(4^n*m)) := by
    have sq : 4^t = 2^t*2^t := by rw [← mul_pow]; norm_num
    rw [pow_add,sq]; linear_combination (4^n*2^t)*he
  have eq₃ : 3^(n+t+1) = 3^t*3^(n+1) := by rw [← pow_add]; congr 1; omega
  unfold Hit
  rw [eq₁,eq₂,eq₃,pow_add 2 n t,pow_add 3 n t]
  have eq₄ : 3^t*3^(n+1)*(2^n*2^t)+3^n*3^t = 3^t*(2^t*(3^(n+1)*2^n)+3^n) := by ring
  rw [eq₄,Nat.mul_lt_mul_left (by positivity : 0 < 3^t),Nat.mul_lt_mul_left (by positivity : 0 < 3^t)]

theorem ancestor {n m t l : ℕ} (he : 2^t*l = 3^t*m) (hh : Hit (n+t) l) : Hit n m := by
  obtain ⟨lo,hi⟩ := (ray he).mp hh
  refine ⟨lo,?_⟩
  by_contra! h
  have bad := Nat.mul_le_mul_left (2^t) h
  have one : 1 ≤ 2^t := Nat.succ_le_of_lt (pow_pos (by decide) _)
  nlinarith only [bad,hi,Nat.mul_le_mul_right (3^n) one]

theorem descend {n u : ℕ} (h : Hit (n+1) (3*u)) : Hit n (2*u) :=
  ancestor (t := 1) (by simp; ring) h

/-- Checking the boundary and excluding nonmultiples of three suffices throughout a tail. -/
theorem tail_iff (B : ℕ) (boundary : Safe B) : (∀ n > B, Safe n) ↔
    ∀ n > B, ∀ m, ¬ 3 ∣ m → ¬ Hit n m := by
  constructor
  · intro h n hn m _ hit; exact ((not_safe_iff n).mpr ⟨m,hit⟩) (h n hn)
  · intro no n hn
    have all : ∀ k ≥ B, Safe k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact boundary
      | succ j hj ih =>
        by_contra nh
        obtain ⟨m,hit⟩ := (not_safe_iff _).mp nh
        by_cases hd : 3 ∣ m
        · obtain ⟨u,rfl⟩ := hd
          exact ((not_safe_iff _).mpr ⟨_,descend hit⟩) ih
        · exact no _ (by omega) _ hd hit
    exact all n hn.le

end OMA.MahlerGap

namespace OMA.MahlerGap

theorem primitive_equation {n m : ℕ} (hn : 0 < n) (hit : Hit n m) (hp : ¬ 3 ∣ m) :
    ∃ d : ℕ, 0 < d ∧ Odd d ∧ m.Coprime d ∧ 3^(n+1)+d = 2^n*m ∧ 2^n*d < 3^n := by
  let d := 2^n*m-3^(n+1)
  have eq : 3^(n+1)+d = 2^n*m := Nat.add_sub_of_le hit.1.le
  have hc : m.Coprime (3^(n+1)) := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hp).symm.pow_right _
  have cop : m.Coprime d := by
    apply Nat.coprime_of_dvd
    intro p pp pm pd
    have hx : p ∣ 2^n*m := dvd_mul_of_dvd_right pm _
    rw [← eq] at hx
    exact (Nat.Prime.not_dvd_one pp) (hc ▸ Nat.dvd_gcd pm ((Nat.dvd_add_iff_left pd).mpr hx))
  have odd : Odd d := by
    have even : Even (2^n*m) := (even_two.pow_of_ne_zero hn.ne').mul_right _
    have odd₀ : Odd (3^(n+1)) := (by decide : Odd (3:ℕ)).pow
    rw [← eq, Nat.even_add] at even
    exact Nat.not_even_iff_odd.mp fun hd => (Nat.not_even_iff_odd.mpr odd₀) (even.mpr hd)
  have sq : 4^n = 2^n*2^n := by rw [← mul_pow]; norm_num
  have hi := hit.2
  rw [sq, Nat.mul_assoc, ← eq, Nat.mul_add] at hi
  exact ⟨d,Nat.sub_pos_of_lt hit.1,odd,cop,eq,by nlinarith only [hi]⟩

theorem primitive_counterexample {B : ℕ} (hB : 1 ≤ B) (safe : Safe B)
    (bad : ∃ j > B, ¬ Safe j) : ∃ n > B, ∃ m d : ℕ, 0 < d ∧ Odd d ∧ ¬ 3 ∣ m ∧
      m.Coprime d ∧ 3^(n+1)+d = 2^n*m ∧ 2^n*d < 3^n := by
  classical
  have ex : ¬ ∀ n > B, Safe n := fun h => by obtain ⟨j,hj,b⟩ := bad; exact b (h j hj)
  rw [tail_iff _ safe] at ex
  push Not at ex
  obtain ⟨n,hn,m,hp,hit⟩ := ex
  obtain ⟨d,hd,odd,cop,eq,lt⟩ := primitive_equation (by omega) hit hp
  exact ⟨n,hn,m,d,hd,odd,hp,cop,eq,lt⟩

end OMA.MahlerGap

theorem OMA.solution : OMA.R_mse_5097283_R1_H2_R2.H2 := by
  intro B hB hsafe bad
  apply OMA.MahlerGap.primitive_counterexample hB hsafe
  obtain ⟨j,hj,h⟩ := bad
  exact ⟨j,hj, Nat.not_le_of_lt h⟩
