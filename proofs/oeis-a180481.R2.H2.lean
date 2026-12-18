import OMAReductions.R_oeis_a180481_R2
open Real (add_one_le_exp div_rpow exp_add exp_le_exp exp_log exp_neg exp_pos log log_div log_exp log_le_log log_le_sub_one_of_pos log_mul log_nonneg log_one log_pos log_pow log_rpow mul_rpow norm_eq_abs norm_of_nonneg one_le_rpow one_sub_inv_le_log_of_pos pi pi_ne_zero pi_pos rpow_add rpow_le_rpow rpow_le_rpow_of_exponent_le rpow_mul rpow_natCast rpow_nonneg rpow_one rpow_zero sq_sqrt sqrt_le_sqrt sqrt_pos)
open Nat (totient)
open ArithmeticFunction (vonMangoldt)
open Finset (Icc Icc_eq_empty Ico Ico_disjoint_Ico_consecutive Ico_union_Ico_eq_Ico Ioc Ioo abs_prod abs_sum_le_sum_abs add_sum_erase card_biUnion_le card_bij card_empty card_eq_sum_card_fiberwise card_erase_of_mem card_filter_add_card_filter_not card_filter_le card_image_le card_image_of_injOn card_image_of_injective card_insert_le card_le_card card_le_card_of_injOn card_le_two card_le_univ card_pair card_pos card_product card_range card_sigma card_singleton card_union_add_card_inter card_union_le card_union_of_disjoint card_univ disjoint_left disjoint_union_left dvd_prod_of_mem eq_empty_iff_forall_notMem filter_mem_eq_inter filter_subset induction mem_Icc mem_Ico mem_Ioc mem_Ioo mem_biUnion mem_erase mem_filter mem_image_of_mem mem_insert_of_mem mem_insert_self mem_of_mem_erase mem_product mem_range mem_sigma mem_union_left mem_union_right mem_univ min'_le min'_mem mul_sum not_nonempty_iff_eq_empty prod_congr prod_const prod_const_one prod_div_distrib prod_empty prod_eq_zero prod_filter_mul_prod_filter_not prod_insert prod_inv_distrib prod_ite prod_le_prod prod_mul_distrib prod_ne_zero_iff prod_nonneg prod_one_add prod_pos prod_pow prod_union prod_union_inter range range_zero single_le_sum sum_Icc_succ_top sum_add_distrib sum_attach sum_bij sum_comm sum_congr sum_const sum_const_zero sum_div sum_empty sum_eq_single sum_eq_zero sum_fiberwise_of_maps_to sum_filter sum_filter_add_sum_filter_not sum_image sum_insert sum_ite sum_le_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_mul_sum sum_nonneg sum_product sum_product' sum_range_sub sum_range_sub' sum_range_succ sum_range_succ' sum_sub_distrib sum_subtype sum_union union_eq_left univ univ_inter)
namespace MertensHelper
open Finset
private lemma sum_Icc_mul_eq_sum_Ico {R:Type*} [CommRing R] (a b:ℕ→R) {m y:ℕ} (hmy:m≤y) : ∑ k∈Icc m y,a k*b k =(∑ k∈Icc m y,a k)*b y +∑ n∈Ico m y,(∑ k∈Icc m n,a k)*(b n-b (n+1)):=by
 induction y,hmy using Nat.le_induction with
 | base =>
   simp
 | succ y hmy ih =>
   have h1:m≤y+1:=Nat.le_succ_of_le hmy
   rw [sum_Icc_succ_top h1,ih,sum_Icc_succ_top h1,sum_Ico_succ_top hmy];ring
private lemma sum_Ico_sub_eq {R:Type*} [AddCommGroup R] (b:ℕ→R) {m y:ℕ} (hmy:m≤y) : ∑ n∈Ico m y,(b n-b (n+1))=b m-b y:=by
 induction y,hmy using Nat.le_induction with
 | base=>simp
 | succ y hmy ih =>
   rw [sum_Ico_succ_top hmy,ih];abel
private lemma norm_sum_Icc_mul_ofReal_antitone_le {E:Type*} [NormedRing E] [NormOneClass E] [NormedAlgebra ℝ E] (a:ℕ→E) (b:ℕ→ℝ) {m y:ℕ} (hmy:m≤y) {M:ℝ} (hA:∀ n∈Icc m y,‖∑ k∈Icc m n,a k‖≤M) (hb_nonneg:0≤b y) (hb_anti:∀ n∈Ico m y,b (n+1)≤b n) : ‖∑ k∈Icc m y,a k*algebraMap ℝ E (b k)‖≤M*b m:=by
 have hid:∀ k,m≤k→∑ i∈Icc m k,a i*algebraMap ℝ E (b i) =(∑ i∈Icc m k,a i)*algebraMap ℝ E (b k) +∑ n∈Ico m k,(∑ i∈Icc m n,a i)*algebraMap ℝ E (b n-b (n+1)):=by
   intro k hmk
   induction k,hmk using Nat.le_induction with
   | base=>simp
   | succ k hmk ih =>
     have h1:m≤k+1:=Nat.le_succ_of_le hmk
     rw [sum_Icc_succ_top h1,ih,sum_Icc_succ_top h1,sum_Ico_succ_top hmk];simp only [map_sub,mul_sub,add_mul];abel
 rw [hid y hmy]
 have hterm1:‖(∑ k∈Icc m y,a k)*algebraMap ℝ E (b y)‖≤M*b y:=by
   calc ‖(∑ k∈Icc m y,a k)*algebraMap ℝ E (b y)‖
       ≤ ‖∑ k∈Icc m y,a k‖*‖algebraMap ℝ E (b y)‖:=norm_mul_le _ _
     _≤M*‖algebraMap ℝ E (b y)‖:=by
         gcongr
         exact hA y (mem_Icc.mpr ⟨hmy,le_rfl⟩)
     _=M*|b y|:=by rw [Algebra.algebraMap_eq_smul_one,norm_smul,norm_one,mul_one,norm_eq_abs]
     _=M*b y:=by rw [abs_of_nonneg hb_nonneg]
 have hterm2 : ‖∑ n∈Ico m y,(∑ k∈Icc m n,a k)*algebraMap ℝ E (b n-b (n+1))‖ ≤ M*(b m-b y):=by
   calc ‖∑ n∈Ico m y,(∑ k∈Icc m n,a k)*algebraMap ℝ E (b n-b (n+1))‖
       ≤ ∑ n∈Ico m y,‖(∑ k∈Icc m n,a k)*algebraMap ℝ E (b n-b (n+1))‖ :=norm_sum_le _ _
     _≤∑ n∈Ico m y,M*(b n-b (n+1)):=by
         refine sum_le_sum fun n hn=>?_
         have hdiff:0≤b n-b (n+1):=sub_nonneg.mpr (hb_anti n hn)
         calc ‖(∑ k∈Icc m n,a k)*algebraMap ℝ E (b n-b (n+1))‖
             ≤ ‖∑ k∈Icc m n,a k‖*‖algebraMap ℝ E (b n-b (n+1))‖:=norm_mul_le _ _
           _≤M*‖algebraMap ℝ E (b n-b (n+1))‖:=by
               gcongr
               exact hA n (mem_Icc.mpr ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le⟩)
           _=M*|b n-b (n+1)|:=by rw [Algebra.algebraMap_eq_smul_one,norm_smul,norm_one,mul_one,norm_eq_abs]
           _=M*(b n-b (n+1)):=by rw [abs_of_nonneg hdiff]
     _=M*∑ n∈Ico m y,(b n-b (n+1)):=by rw [← mul_sum]
     _=M*(b m-b y):=by rw [sum_Ico_sub_eq b hmy]
 calc ‖(∑ k∈Icc m y,a k)*algebraMap ℝ E (b y) +
       ∑ n∈Ico m y,(∑ k∈Icc m n,a k)*algebraMap ℝ E (b n-b (n+1))‖
     ≤ ‖(∑ k∈Icc m y,a k)*algebraMap ℝ E (b y)‖ +‖∑ n∈Ico m y,(∑ k∈Icc m n,a k)*algebraMap ℝ E (b n-b (n+1))‖ :=norm_add_le _ _
   _≤M*b y+M*(b m-b y):=add_le_add hterm1 hterm2
   _=M*b m:=by ring
private lemma sum_log_Icc_eq_sum_div_mul_vonMangoldt (y:ℕ) : ∑ n∈Icc 1 y,log (n:ℝ) =∑ d∈Icc 1 y,((y/d:ℕ):ℝ)*vonMangoldt d:=by
 have h1:∑ n∈Icc 1 y,log (n:ℝ) =∑ n∈Icc 1 y,∑ d∈n.divisors,vonMangoldt d:=by
   refine sum_congr rfl fun n _=>?_
   exact (ArithmeticFunction.vonMangoldt_sum (n:=n)).symm
 rw [h1,sum_sigma']
 have h2:∑ d∈Icc 1 y,((y/d:ℕ):ℝ)*vonMangoldt d =∑ x∈(Icc 1 y).sigma (fun d=>Icc 1 (y/d)),vonMangoldt x.1:=by
   rw [sum_sigma]
   refine sum_congr rfl fun d _=>?_
   simp [Nat.card_Icc]
 rw [h2]
 refine sum_bij (fun p _=>⟨p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_
 · rintro ⟨n,d⟩ hp
   simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at hp ⊢
   rcases hp with ⟨⟨hn1,hny⟩,⟨hdn,hn0⟩⟩
   have hd_pos:0<d:=Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
   have hdy:d≤y:=(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn).trans hny
   refine ⟨⟨hd_pos,hdy⟩,⟨?_,Nat.div_le_div_right hny⟩⟩
   exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn) hd_pos
 · rintro ⟨n1,d1⟩ hp1 ⟨n2,d2⟩ hp2 heq
   simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
   rcases heq with ⟨rfl,hdiv⟩
   simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at hp1 hp2
   have h1:n1=d1*(n1/d1):=(Nat.mul_div_cancel' hp1.2.1).symm
   have h2:n2=d1*(n2/d1):=(Nat.mul_div_cancel' hp2.2.1).symm
   have hneq:n1=n2:=by rw [h1,h2,hdiv]
   subst hneq;rfl
 · rintro ⟨d,k⟩ hdk
   simp only [mem_sigma,mem_Icc] at hdk
   rcases hdk with ⟨⟨hd1,hdy⟩,⟨hk1,hky⟩⟩
   refine ⟨⟨d*k,d⟩,?_,?_⟩
   · simp only [mem_sigma,mem_Icc,Nat.mem_divisors]
     refine ⟨⟨Nat.mul_pos hd1 hk1,?_⟩,dvd_mul_right d k,(Nat.mul_pos hd1 hk1).ne'⟩
     exact (Nat.mul_le_mul_left d hky).trans (Nat.mul_div_le y d)
   · simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and]
     exact Nat.mul_div_cancel_left k hd1
 · intro _ _
   rfl
private lemma sum_log_Icc_le {y:ℕ} : ∑ n∈Icc 1 y,log (n:ℝ)≤(y:ℝ)*log (y:ℝ):=by
 calc ∑ n∈Icc 1 y,log (n:ℝ)
     ≤ ∑ _n∈Icc 1 y,log (y:ℝ):=by
       refine sum_le_sum fun n hn=>?_
       have hn1:1≤n:=(mem_Icc.mp hn).1
       have hny:n≤y:=(mem_Icc.mp hn).2
       exact log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hny)
   _=(y:ℝ)*log (y:ℝ):=by simp [Nat.card_Icc]
private lemma sum_log_Icc_ge {y:ℕ} (hy:1≤y) : (y:ℝ)*log (y:ℝ)-(y:ℝ)≤∑ n∈Icc 1 y,log (n:ℝ):=by
 induction y,hy using Nat.le_induction with
 | base =>
   simp
 | succ y hy ih =>
   rw [sum_Icc_succ_top (Nat.le_succ_of_le hy)]
   have hy_pos:(0:ℝ)<(y:ℝ):=by exact_mod_cast hy
   have hlog:log (((y:ℝ)+1)/(y:ℝ))≤((y:ℝ)+1)/(y:ℝ)-1 :=log_le_sub_one_of_pos (by positivity)
   have hstep:(y:ℝ)*(log ((y:ℝ)+1)-log (y:ℝ))≤1:=by
     rw [← log_div (by positivity) hy_pos.ne']
     calc (y:ℝ)*log (((y:ℝ)+1)/(y:ℝ))
         ≤ (y:ℝ)*(((y:ℝ)+1)/(y:ℝ)-1) :=mul_le_mul_of_nonneg_left hlog hy_pos.le
       _=1:=by field_simp;ring
   push_cast;linarith
theorem sum_prime_log_div_le : ∃ C:ℝ,∀ y:ℕ,2≤y → ∑ r∈(Icc 1 y).filter Nat.Prime,log (r:ℝ)/(r:ℝ) ≤ log (y:ℝ)+C:=by
 refine ⟨log 4,fun y hy=>?_⟩
 have hy1:1≤y:=le_trans (by decide) hy
 have hy_pos:(0:ℝ)<(y:ℝ):=by exact_mod_cast hy1
 have h1:∑ r∈(Icc 1 y).filter Nat.Prime,((y/r:ℕ):ℝ)*log (r:ℝ) ≤ (y:ℝ)*log (y:ℝ):=by
   calc ∑ r∈(Icc 1 y).filter Nat.Prime,((y/r:ℕ):ℝ)*log (r:ℝ)
       = ∑ r∈(Icc 1 y).filter Nat.Prime,((y/r:ℕ):ℝ)*vonMangoldt r:=by
         refine sum_congr rfl fun r hr=>?_
         rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hr).2]
     _≤∑ d∈Icc 1 y,((y/d:ℕ):ℝ)*vonMangoldt d:=by
         refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _=>?_
         exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
     _=∑ n∈Icc 1 y,log (n:ℝ):=(sum_log_Icc_eq_sum_div_mul_vonMangoldt y).symm
     _≤(y:ℝ)*log (y:ℝ):=sum_log_Icc_le
 have h2:(y:ℝ)*(∑ r∈(Icc 1 y).filter Nat.Prime,log (r:ℝ)/(r:ℝ)) - Chebyshev.theta (y:ℝ) ≤ ∑ r∈(Icc 1 y).filter Nat.Prime,((y/r:ℕ):ℝ)*log (r:ℝ):=by
   have htheta:Chebyshev.theta (y:ℝ) =∑ r∈(Icc 1 y).filter Nat.Prime,log (r:ℝ):=by
     unfold Chebyshev.theta;rw [Nat.floor_natCast]
     refine sum_congr ?_ fun _ _=>rfl
     ext r
     simp only [mem_filter,mem_Ioc,mem_Icc];exact ⟨fun ⟨⟨h0,hry⟩,hp⟩=>⟨⟨h0,hry⟩,hp⟩,fun ⟨⟨h1,hry⟩,hp⟩=>⟨⟨h1,hry⟩,hp⟩⟩
   rw [htheta,mul_sum,← sum_sub_distrib]
   refine sum_le_sum fun r hr=>?_
   have hrp:r.Prime:=(mem_filter.mp hr).2
   have hr_pos:(0:ℝ)<(r:ℝ):=by exact_mod_cast hrp.pos
   have hlog_nn:0≤log (r:ℝ):=log_nonneg (by exact_mod_cast hrp.one_le)
   have hdiv:(y:ℝ)/(r:ℝ)-1≤((y/r:ℕ):ℝ):=by
     have hlt:y<r*(y/r)+r:=by
       have:=Nat.div_add_mod y r
       have:=Nat.mod_lt y hrp.pos
       omega
     have hlt':(y:ℝ)<(r:ℝ)*(((y/r:ℕ):ℝ)+1):=by
       have:(y:ℝ)<((r*(y/r)+r:ℕ):ℝ):=by exact_mod_cast hlt
       push_cast at this;linarith
     rw [sub_le_iff_le_add,div_le_iff₀ hr_pos];linarith
   have hmul:=mul_le_mul_of_nonneg_right hdiv hlog_nn
   calc (y:ℝ)*(log (r:ℝ)/(r:ℝ))-log (r:ℝ)
       = ((y:ℝ)/(r:ℝ)-1)*log (r:ℝ):=by ring
     _≤((y/r:ℕ):ℝ)*log (r:ℝ):=hmul
 have htheta_ub:Chebyshev.theta (y:ℝ)≤log 4*(y:ℝ) :=Chebyshev.theta_le_log4_mul_x hy_pos.le
 have hcomb:(y:ℝ)*(∑ r∈(Icc 1 y).filter Nat.Prime,log (r:ℝ)/(r:ℝ)) ≤ (y:ℝ)*(log (y:ℝ)+log 4):=by linarith
 exact le_of_mul_le_mul_left hcomb hy_pos
private lemma sum_vonMangoldt_not_prime_div_le : ∃ C:ℝ,0≤C∧∀ y:ℕ,∑ d∈(Icc 1 y).filter (fun d=>¬ d.Prime),vonMangoldt d/(d:ℝ)≤C:=by
 obtain ⟨K,hK⟩:=Chebyshev.psi_sub_theta_le_mul_sqrt
 have hK0:0≤K:=by
   have:=hK 1
   simp only [Chebyshev.psi_one,Chebyshev.theta_one,sub_self,Real.sqrt_one,mul_one] at this;exact this
 refine ⟨3*K,by linarith,fun y=>?_⟩
 rcases Nat.eq_zero_or_pos y with rfl | hy
 · simp [hK0]
 let a:ℕ→ℝ:=fun d=>if ¬ d.Prime then vonMangoldt d else 0
 have hA:∀ n:ℕ,∑ d∈Icc 1 n,a d=Chebyshev.psi (n:ℝ)-Chebyshev.theta (n:ℝ):=by
   intro n;rw [Chebyshev.psi_sub_theta_eq_sum_not_prime (n:ℝ),Nat.floor_natCast,sum_filter]
   refine sum_congr ?_ fun _ _=>rfl
   ext d
   simp only [mem_Icc,mem_Ioc];omega
 have hrewrite : ∑ d∈(Icc 1 y).filter (fun d=>¬ d.Prime),vonMangoldt d/(d:ℝ) =∑ d∈Icc 1 y,a d*(1/(d:ℝ)):=by
   rw [sum_filter]
   refine sum_congr rfl fun d _=>?_
   simp only [a]
   split_ifs <;> ring
 rw [hrewrite,sum_Icc_mul_eq_sum_Ico a (fun d=>1/(d:ℝ)) hy]
 have h1:(∑ d∈Icc 1 y,a d)*(1/(y:ℝ))≤K:=by
   rw [hA y]
   have hy_pos:(0:ℝ)<(y:ℝ):=by exact_mod_cast hy
   have hsqrt_le:Real.sqrt (y:ℝ)≤(y:ℝ):=by
     have:(1:ℝ)≤(y:ℝ):=by exact_mod_cast hy
     calc Real.sqrt (y:ℝ)≤Real.sqrt ((y:ℝ)*(y:ℝ)) :=
           sqrt_le_sqrt (by nlinarith)
       _=(y:ℝ):=Real.sqrt_mul_self hy_pos.le
   calc (Chebyshev.psi (y:ℝ)-Chebyshev.theta (y:ℝ))*(1/(y:ℝ))
       ≤ (K*Real.sqrt (y:ℝ))*(1/(y:ℝ)):=by
         gcongr
         exact hK (y:ℝ)
     _≤(K*(y:ℝ))*(1/(y:ℝ)):=by gcongr
     _=K:=by field_simp
 have h2:∑ n∈Ico 1 y,(∑ d∈Icc 1 n,a d)*(1/(n:ℝ)-1/((n+1:ℕ):ℝ)) ≤ 2*K:=by
   calc ∑ n∈Ico 1 y,(∑ d∈Icc 1 n,a d)*(1/(n:ℝ)-1/((n+1:ℕ):ℝ))
       ≤ ∑ n∈Ico 1 y,(K*Real.sqrt (n:ℝ))*(1/(n:ℝ)-1/((n+1:ℕ):ℝ)):=by
         refine sum_le_sum fun n hn=>?_
         rw [hA n]
         have hn1:(1:ℝ)≤(n:ℝ):=by exact_mod_cast (mem_Ico.mp hn).1
         have hdiff:0≤1/(n:ℝ)-1/((n+1:ℕ):ℝ):=by
           rw [sub_nonneg];push_cast
           exact one_div_le_one_div_of_le (by linarith) (by linarith)
         exact mul_le_mul_of_nonneg_right (hK (n:ℝ)) hdiff
     _≤∑ n∈Ico 1 y,(2*K)*(1/Real.sqrt (n:ℝ)-1/Real.sqrt ((n+1:ℕ):ℝ)):=by
         refine sum_le_sum fun n hn=>?_
         have hn1:(1:ℝ)≤(n:ℝ):=by exact_mod_cast (mem_Ico.mp hn).1
         have hn_pos:(0:ℝ)<(n:ℝ):=by linarith
         have hsn:0<Real.sqrt (n:ℝ):=sqrt_pos.mpr hn_pos
         have hsn1:0<Real.sqrt ((n+1:ℕ):ℝ) :=sqrt_pos.mpr (by positivity)
         have hsqn:Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ)=(n:ℝ) :=Real.mul_self_sqrt hn_pos.le
         have hsqn1:Real.sqrt ((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ) =((n+1:ℕ):ℝ):=Real.mul_self_sqrt (by positivity)
         have hsn_le:Real.sqrt (n:ℝ)≤Real.sqrt ((n+1:ℕ):ℝ) :=sqrt_le_sqrt (by push_cast;linarith)
         have hstep:Real.sqrt (n:ℝ)*(1/(n:ℝ)-1/((n+1:ℕ):ℝ)) ≤ 2*(1/Real.sqrt (n:ℝ)-1/Real.sqrt ((n+1:ℕ):ℝ)):=by
           have hident1 : Real.sqrt (n:ℝ)*(1/(n:ℝ)-1/((n+1:ℕ):ℝ)) =1/(Real.sqrt (n:ℝ)*((n+1:ℕ):ℝ)):=by
             have hne1:(n:ℝ)≠0:=hn_pos.ne'
             have hne2:((n+1:ℕ):ℝ)≠0:=by positivity
             have hne3:Real.sqrt (n:ℝ)≠0:=hsn.ne'
             field_simp;push_cast;nlinarith [hsqn]
           have hident2 : 1/Real.sqrt (n:ℝ)-1/Real.sqrt ((n+1:ℕ):ℝ) =1/(Real.sqrt (n:ℝ)*Real.sqrt ((n+1:ℕ):ℝ) *(Real.sqrt ((n+1:ℕ):ℝ)+Real.sqrt (n:ℝ))):=by
             have hne3:Real.sqrt (n:ℝ)≠0:=hsn.ne'
             have hne4:Real.sqrt ((n+1:ℕ):ℝ)≠0:=hsn1.ne'
             have hne5:Real.sqrt ((n+1:ℕ):ℝ)+Real.sqrt (n:ℝ)≠0:=by positivity
             field_simp
             have:((n+1:ℕ):ℝ)-(n:ℝ)=1:=by push_cast;ring
             nlinarith [hsqn,hsqn1]
           rw [hident1,hident2]
           have hden:Real.sqrt (n:ℝ)*Real.sqrt ((n+1:ℕ):ℝ) *(Real.sqrt ((n+1:ℕ):ℝ)+Real.sqrt (n:ℝ)) ≤ 2*(Real.sqrt (n:ℝ)*((n+1:ℕ):ℝ)):=by
             have hle1:Real.sqrt ((n+1:ℕ):ℝ)+Real.sqrt (n:ℝ) ≤ 2*Real.sqrt ((n+1:ℕ):ℝ):=by linarith
             calc Real.sqrt (n:ℝ)*Real.sqrt ((n+1:ℕ):ℝ) *
                   (Real.sqrt ((n+1:ℕ):ℝ)+Real.sqrt (n:ℝ))
                 ≤ Real.sqrt (n:ℝ)*Real.sqrt ((n+1:ℕ):ℝ) *(2*Real.sqrt ((n+1:ℕ):ℝ)):=by exact mul_le_mul_of_nonneg_left hle1 (by positivity)
               _=2*(Real.sqrt (n:ℝ) *(Real.sqrt ((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ))):=by ring
               _=2*(Real.sqrt (n:ℝ)*((n+1:ℕ):ℝ)):=by rw [hsqn1]
           rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
           linarith
         have hmul:=mul_le_mul_of_nonneg_left hstep hK0
         linarith
     _=(2*K)*∑ n∈Ico 1 y,(1/Real.sqrt (n:ℝ)-1/Real.sqrt ((n+1:ℕ):ℝ)):=by rw [← mul_sum]
     _=(2*K)*(1/Real.sqrt (1:ℝ)-1/Real.sqrt (y:ℝ)):=by
         rw [sum_Ico_sub_eq (fun n=>1/Real.sqrt (n:ℝ)) hy];simp
     _≤2*K:=by
         rw [Real.sqrt_one,div_one]
         have:0≤1/Real.sqrt (y:ℝ):=by positivity
         nlinarith
 linarith
private lemma sum_prime_log_div_ge : ∃ C:ℝ,∀ y:ℕ,2≤y → log (y:ℝ)-C ≤ ∑ r∈(Icc 1 y).filter Nat.Prime,log (r:ℝ)/(r:ℝ):=by
 obtain ⟨C0,_,hC0⟩:=sum_vonMangoldt_not_prime_div_le
 refine ⟨1+C0,fun y hy=>?_⟩
 have hy1:1≤y:=le_trans (by decide) hy
 have hy_pos:(0:ℝ)<(y:ℝ):=by exact_mod_cast hy1
 have h1:(y:ℝ)*log (y:ℝ)-(y:ℝ) ≤ (y:ℝ)*∑ d∈Icc 1 y,vonMangoldt d/(d:ℝ):=by
   calc (y:ℝ)*log (y:ℝ)-(y:ℝ)
       ≤ ∑ n∈Icc 1 y,log (n:ℝ):=sum_log_Icc_ge hy1
     _=∑ d∈Icc 1 y,((y/d:ℕ):ℝ)*vonMangoldt d :=sum_log_Icc_eq_sum_div_mul_vonMangoldt y
     _≤∑ d∈Icc 1 y,((y:ℝ)/(d:ℝ))*vonMangoldt d:=by
         refine sum_le_sum fun d hd=>?_
         have hd_pos:(0:ℝ)<(d:ℝ):=by exact_mod_cast (mem_Icc.mp hd).1
         have hdiv:((y/d:ℕ):ℝ)≤(y:ℝ)/(d:ℝ):=by
           rw [le_div_iff₀ hd_pos]
           exact_mod_cast Nat.div_mul_le_self y d
         exact mul_le_mul_of_nonneg_right hdiv ArithmeticFunction.vonMangoldt_nonneg
     _=(y:ℝ)*∑ d∈Icc 1 y,vonMangoldt d/(d:ℝ):=by
         rw [mul_sum]
         refine sum_congr rfl fun d _=>?_
         ring
 have h2:log (y:ℝ)-1 ≤ ∑ d∈Icc 1 y,vonMangoldt d/(d:ℝ):=by
   have:(y:ℝ)*(log (y:ℝ)-1) ≤ (y:ℝ)*∑ d∈Icc 1 y,vonMangoldt d/(d:ℝ):=by linarith
   exact le_of_mul_le_mul_left this hy_pos
 have hsplit : ∑ d∈Icc 1 y,vonMangoldt d/(d:ℝ) =∑ r∈(Icc 1 y).filter Nat.Prime,log (r:ℝ)/(r:ℝ) +∑ d∈(Icc 1 y).filter (fun d=>¬ d.Prime),vonMangoldt d/(d:ℝ):=by
   rw [← sum_filter_add_sum_filter_not (Icc 1 y) Nat.Prime]
   congr 1
   refine sum_congr rfl fun r hr=>?_
   rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hr).2]
 linarith [hC0 y]
theorem sum_prime_inv_ge : ∃ C:ℝ,∀ y:ℕ,3≤y → log (log (y:ℝ))-C ≤ ∑ r∈(Icc 1 y).filter Nat.Prime,(1:ℝ)/(r:ℝ):=by
 obtain ⟨C1,hC1⟩:=sum_prime_log_div_ge
 let log2:=log (2:ℝ)
 have hlog2_pos:0<log2:=log_pos (by norm_num)
 refine ⟨C1/log2+log log2+1/log2^2-1,fun y hy=>?_⟩
 have hy2:2≤y:=le_trans (by decide) hy
 let a:ℕ→ℝ:=fun k=>if k.Prime then log (k:ℝ)/(k:ℝ) else 0
 let b:ℕ→ℝ:=fun k=>1/log (k:ℝ)
 have hS:∀ n:ℕ,2≤n → ∑ k∈Icc 2 n,a k=∑ r∈(Icc 1 n).filter Nat.Prime,log (r:ℝ)/(r:ℝ):=by
   intro n _;rw [sum_filter]
   have hsub:(∑ k∈Icc 1 n,if k.Prime then log (k:ℝ)/(k:ℝ) else 0) =(if Nat.Prime 1 then log ((1:ℕ):ℝ)/((1:ℕ):ℝ) else 0) +∑ k∈Icc 2 n,if k.Prime then log (k:ℝ)/(k:ℝ) else 0:=by
     have:Icc 1 n=insert 1 (Icc 2 n):=by
       ext k
       simp only [mem_Icc,mem_insert];omega
     rw [this,sum_insert (by simp)]
   rw [hsub,if_neg Nat.not_prime_one,zero_add]
 have hlhs:∑ r∈(Icc 1 y).filter Nat.Prime,(1:ℝ)/(r:ℝ) =∑ k∈Icc 2 y,a k*b k:=by
   rw [sum_filter]
   have hsub:(∑ k∈Icc 1 y,if k.Prime then (1:ℝ)/(k:ℝ) else 0) =(if Nat.Prime 1 then (1:ℝ)/((1:ℕ):ℝ) else 0) +∑ k∈Icc 2 y,if k.Prime then (1:ℝ)/(k:ℝ) else 0:=by
     have:Icc 1 y=insert 1 (Icc 2 y):=by
       ext k
       simp only [mem_Icc,mem_insert];omega
     rw [this,sum_insert (by simp)]
   rw [hsub,if_neg Nat.not_prime_one,zero_add]
   refine sum_congr rfl fun k hk=>?_
   simp only [a,b]
   split_ifs with hkp
   · have hlogk:log (k:ℝ)≠0 :=(log_pos (by exact_mod_cast hkp.one_lt)).ne'
     field_simp
   · ring
 rw [hlhs,sum_Icc_mul_eq_sum_Ico a b hy2]
 have hby_pos:0<b y:=by
   dsimp only [b]
   exact one_div_pos.mpr (log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide:1<2) hy2)))
 have hterm1:(log (y:ℝ)-C1)*b y≤(∑ k∈Icc 2 y,a k)*b y:=by
   rw [hS y hy2];exact mul_le_mul_of_nonneg_right (hC1 y hy2) hby_pos.le
 have hterm2 : ∑ n∈Ico 2 y,(log (n:ℝ)-C1)*(b n-b (n+1)) ≤ ∑ n∈Ico 2 y,(∑ k∈Icc 2 n,a k)*(b n-b (n+1)):=by
   refine sum_le_sum fun n hn=>?_
   have hn2:2≤n:=(mem_Ico.mp hn).1
   rw [hS n hn2]
   have hlogn_pos:0<log (n:ℝ) :=log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide:1<2) hn2))
   have hdiff:0≤b n-b (n+1):=by
     dsimp only [b];rw [sub_nonneg]
     exact one_div_le_one_div_of_le hlogn_pos
       (log_le_log (by positivity) (by push_cast;linarith))
   exact mul_le_mul_of_nonneg_right (hC1 n hn2) hdiff
 have hteleC : (log (y:ℝ)-C1)*b y +∑ n∈Ico 2 y,(log (n:ℝ)-C1)*(b n-b (n+1)) =1-C1/log2+∑ n∈Ico 2 y,log (n:ℝ)*(b n-b (n+1)):=by
   have hlogy_ne:log (y:ℝ)≠0 :=(log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide:1<2) hy2))).ne'
   have hsplit:∑ n∈Ico 2 y,(log (n:ℝ)-C1)*(b n-b (n+1)) =(∑ n∈Ico 2 y,log (n:ℝ)*(b n-b (n+1))) - C1*∑ n∈Ico 2 y,(b n-b (n+1)):=by
     rw [mul_sum,← sum_sub_distrib]
     refine sum_congr rfl fun n _=>?_
     ring
   rw [hsplit,sum_Ico_sub_eq b hy2]
   have h1:log (y:ℝ)*b y=1:=by
     dsimp only [b];field_simp
   have h2:b 2=1/log2:=by
     dsimp only [b,log2]
     norm_cast
   rw [sub_mul,h1]
   have h3:C1*(b 2-b y)=C1/log2-C1*b y:=by rw [h2];ring
   linarith
 have hmain : log (log (y:ℝ))-log log2-1/log2^2 ≤ ∑ n∈Ico 2 y,log (n:ℝ)*(b n-b (n+1)):=by
   have hpoint:∀ n∈Ico 2 y,(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))) - (1/log2^2)*(1/((n-1:ℕ):ℝ)-1/(n:ℝ)) ≤ log (n:ℝ)*(b n-b (n+1)):=by
     intro n hn
     have hn2:2≤n:=(mem_Ico.mp hn).1
     have hn_pos:(0:ℝ)<(n:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by decide:0<2) hn2)
     set u:=log (n:ℝ)
     set v:=log ((n+1:ℕ):ℝ)
     have hu_ge:log2≤u :=log_le_log (by norm_num) (by exact_mod_cast hn2)
     have hu_pos:0<u:=lt_of_lt_of_le hlog2_pos hu_ge
     have huv:u≤v:=log_le_log hn_pos (by push_cast;linarith)
     have hv_pos:0<v:=lt_of_lt_of_le hu_pos huv
     have hlogvu:log v-log u≤(v-u)/u:=by
       rw [← log_div hv_pos.ne' hu_pos.ne']
       calc log (v/u)≤v/u-1:=log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
         _=(v-u)/u:=by field_simp
     have hvu_ub:v-u≤1/(n:ℝ):=by
       dsimp only [u,v]
       rw [← log_div (by positivity) hn_pos.ne']
       calc log (((n+1:ℕ):ℝ)/(n:ℝ))
           ≤ ((n+1:ℕ):ℝ)/(n:ℝ)-1 :=log_le_sub_one_of_pos (by positivity)
         _=1/(n:ℝ):=by push_cast;field_simp;ring
     have hdiff_id:(v-u)/u-u*(b n-b (n+1))=(v-u)^2/(u*v):=by
       dsimp only [b]
       change (v-u)/u-u*(1/u-1/v)=(v-u)^2/(u*v)
       field_simp
     have hsq_le:(v-u)^2/(u*v)≤(1/log2^2)*(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
       have h1:(v-u)^2≤(1/(n:ℝ))^2:=by
         have hnn:0≤v-u:=sub_nonneg.mpr huv
         nlinarith
       have h2:log2^2≤u*v:=by
         have hv_ge:log2≤v:=le_trans hu_ge huv
         nlinarith
       have h3:(v-u)^2/(u*v)≤(1/(n:ℝ))^2/log2^2:=by exact div_le_div₀ (by positivity) h1 (by positivity) h2
       have hn1_pos:(0:ℝ)<((n-1:ℕ):ℝ):=by
         have:1≤n-1:=by omega
         exact_mod_cast this
       have hn1_eq:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by
         have:1≤n:=by omega
         rw [Nat.cast_sub this,Nat.cast_one]
       have h4:(1/(n:ℝ))^2≤1/((n-1:ℕ):ℝ)-1/(n:ℝ):=by
         rw [hn1_eq]
         have hne1:(n:ℝ)-1≠0:=by linarith [hn1_eq,hn1_pos]
         have hne2:(n:ℝ)≠0:=hn_pos.ne'
         have hsub:1/((n:ℝ)-1)-1/(n:ℝ)=1/(((n:ℝ)-1)*(n:ℝ)):=by field_simp;ring
         rw [hsub,one_div_pow]
         exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
       calc (v-u)^2/(u*v)
           ≤ (1/(n:ℝ))^2/log2^2:=h3
         _=(1/log2^2)*(1/(n:ℝ))^2:=by ring
         _≤(1/log2^2)*(1/((n-1:ℕ):ℝ)-1/(n:ℝ)) :=mul_le_mul_of_nonneg_left h4 (by positivity)
     linarith
   have hsum:=sum_le_sum hpoint
   rw [sum_sub_distrib,← mul_sum] at hsum
   have ht1:∑ n∈Ico 2 y,(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))) =log (log (y:ℝ))-log log2:=by
     have:=sum_Ico_sub_eq (fun n=>-log (log (n:ℝ))) hy2
     have heq:∑ n∈Ico 2 y,(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))) =∑ n∈Ico 2 y,(-log (log (n:ℝ))-(-log (log ((n+1:ℕ):ℝ)))):=by
       refine sum_congr rfl fun n _=>?_
       ring
     rw [heq,this];dsimp only [log2]
     norm_cast
     ring
   have ht2:∑ n∈Ico 2 y,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))≤1:=by
     have heq:∑ n∈Ico 2 y,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)) =∑ m∈Ico 1 (y-1),(1/(m:ℝ)-1/((m+1:ℕ):ℝ)):=by
       refine sum_bij (fun n _=>n-1) ?_ ?_ ?_ ?_
       · intro n hn
         simp only [mem_Ico] at hn ⊢;omega
       · intro n1 hn1 n2 hn2 h
         simp only [mem_Ico] at hn1 hn2;omega
       · intro m hm
         simp only [mem_Ico] at hm
         refine ⟨m+1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
       · intro n hn
         have hn2:2≤n:=(mem_Ico.mp hn).1
         have:n-1+1=n:=by omega
         rw [this]
     rw [heq,sum_Ico_sub_eq (fun m=>1/(m:ℝ)) (by omega:1≤y-1)]
     have:0≤1/((y-1:ℕ):ℝ):=by positivity
     simp only [Nat.cast_one,div_one];linarith
   have hmul2:(1/log2^2)*∑ n∈Ico 2 y,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)) ≤ 1/log2^2:=by
     calc (1/log2^2)*∑ n∈Ico 2 y,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))
         ≤ (1/log2^2)*1:=mul_le_mul_of_nonneg_left ht2 (by positivity)
       _=1/log2^2:=mul_one _
   linarith
 linarith
private lemma exp_le_one_add_three_mul {t:ℝ} (ht0:0≤t) (ht1:t≤1) : Real.exp t≤1+3*t:=by
 have h1:1-t/2≤Real.exp (-t/2):=by
   have:=add_one_le_exp (-t/2)
   linarith
 have hpos:0<1-t/2:=by linarith
 have h2:Real.exp (t/2)≤1/(1-t/2):=by
   rw [le_div_iff₀ hpos,mul_comm]
   have hmul:(1-t/2)*Real.exp (t/2)≤Real.exp (-t/2)*Real.exp (t/2) :=mul_le_mul_of_nonneg_right h1 (exp_pos _).le
   rw [← exp_add] at hmul
   have:-t/2+t/2=0:=by ring
   rw [this,Real.exp_zero] at hmul;exact hmul
 have h3:1/(1-t/2)≤1+t:=by
   rw [div_le_iff₀ hpos];nlinarith
 have h4:Real.exp (t/2)≤1+t:=le_trans h2 h3
 have hsq:Real.exp t=Real.exp (t/2)*Real.exp (t/2):=by
   rw [← exp_add];ring_nf
 rw [hsq];nlinarith [exp_pos (t/2)]
private lemma squarefree_prod_of_prime {S:Finset ℕ} (hS:∀ r∈S,r.Prime) : Squarefree (∏ r∈S,r):=by
 classical
 induction S using induction with
 | empty=>simp
 | insert r s hrs ih =>
   rw [prod_insert hrs]
   have hrp:r.Prime:=hS r (mem_insert_self r s)
   have hsp:∀ q∈s,q.Prime:=fun q hq=>hS q (mem_insert_of_mem hq)
   have hcop:Nat.Coprime r (∏ q∈s,q):=by
     refine Nat.Coprime.prod_right fun q hq=>?_
     have hqp:q.Prime:=hsp q hq
     have hne:r≠q:=fun h=>hrs (h ▸ hq)
     exact (Nat.coprime_primes hrp hqp).mpr hne
   exact (Nat.squarefree_mul hcop).mpr ⟨hrp.squarefree,ih hsp⟩
theorem selberg_rankin_lower_bound (r0:ℕ) (h:ℕ→ℝ) (hh0:∀ r,r.Prime→ r0<r→0≤h r) (hh1:∀ r,r.Prime→ r0<r→h r≤10/(r:ℝ)) : ∃ Z0:ℕ,∀ z:ℕ,Z0≤z →
     let y:=Nat.floor ((z:ℝ)^((1:ℝ)/60))
     let Pset:=(Ioc r0 z).filter Nat.Prime
     let Py:=(Ioc r0 y).filter Nat.Prime
     (1/2:ℝ)*∏ r∈Py,(1+h r) ≤ ∑ l∈(Icc 1 z).filter (fun l=>Squarefree l∧∀ r∈l.primeFactors,r∈Pset),∏ r∈l.primeFactors,h r:=by
 obtain ⟨C,hC⟩:=sum_prime_log_div_le
 set C1:ℝ:=max C 0
 have hC1_nn:0≤C1:=le_max_right C 0
 have hC1:∀ y:ℕ,2≤y → ∑ r∈(Icc 1 y).filter Nat.Prime,log (r:ℝ)/(r:ℝ)≤log (y:ℝ)+C1 :=fun y hy=>(hC y hy).trans (add_le_add_right (le_max_left C 0) _)
 set Y0:ℕ:=max 2 (Nat.ceil (Real.exp (2*C1+1)))
 refine ⟨Y0^60,fun z hz=>?_⟩
 dsimp only
 set y:=Nat.floor ((z:ℝ)^((1:ℝ)/60))
 set Pset:=(Ioc r0 z).filter Nat.Prime
 set Py:=(Ioc r0 y).filter Nat.Prime
 set Lset:=(Icc 1 z).filter (fun l=>Squarefree l∧∀ r∈l.primeFactors,r∈Pset)
 have hY0_ge2:2≤Y0:=le_max_left _ _
 have hz_ge_Y0:(Y0:ℝ)≤(z:ℝ)^((1:ℝ)/60):=by
   have hz':((Y0:ℝ)^(60:ℕ))≤(z:ℝ):=by exact_mod_cast hz
   calc (Y0:ℝ)=((Y0:ℝ)^(60:ℝ))^((1:ℝ)/60):=by
         rw [← rpow_mul (by positivity)]
         norm_num
     _=((Y0:ℝ)^(60:ℕ))^((1:ℝ)/60):=by
         rw [← rpow_natCast (Y0:ℝ) 60];norm_num
     _≤(z:ℝ)^((1:ℝ)/60):=rpow_le_rpow (by positivity) hz' (by positivity)
 have hy_ge_Y0:Y0≤y:=Nat.le_floor hz_ge_Y0
 have hy2:2≤y:=le_trans hY0_ge2 hy_ge_Y0
 have hy_pos:(0:ℝ)<(y:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by decide:0<2) hy2)
 have hz1:1≤z:=by
   have h1:1≤Y0^60:=Nat.one_le_pow 60 Y0 (by omega)
   exact le_trans h1 hz
 have hz_pos:(0:ℝ)<(z:ℝ):=by exact_mod_cast hz1
 have hy_le_z:y≤z:=by
   have h1:(y:ℝ)≤(z:ℝ)^((1:ℝ)/60):=Nat.floor_le (by positivity)
   have h2:(z:ℝ)^((1:ℝ)/60)≤(z:ℝ)^(1:ℝ) :=rpow_le_rpow_of_exponent_le (by exact_mod_cast hz1) (by norm_num)
   rw [rpow_one] at h2
   exact_mod_cast le_trans h1 h2
 have hPy_sub_Pset:Py⊆Pset:=by
   intro r hr;simp only [Py,Pset,mem_filter,mem_Ioc] at hr ⊢;exact ⟨⟨hr.1.1,hr.1.2.trans hy_le_z⟩,hr.2⟩
 have hlogy_ge:2*C1+1≤log (y:ℝ):=by
   have h1:Real.exp (2*C1+1)≤(Y0:ℝ):=by
     have hceil:Real.exp (2*C1+1)≤(Nat.ceil (Real.exp (2*C1+1)):ℝ) :=Nat.le_ceil _
     have hle:(Nat.ceil (Real.exp (2*C1+1)):ℝ)≤(Y0:ℝ):=by
       exact_mod_cast le_max_right 2 (Nat.ceil (Real.exp (2*C1+1)))
     exact le_trans hceil hle
   have h2:Real.exp (2*C1+1)≤(y:ℝ):=le_trans h1 (by exact_mod_cast hy_ge_Y0)
   calc 2*C1+1=log (Real.exp (2*C1+1)):=(log_exp _).symm
     _≤log (y:ℝ):=log_le_log (exp_pos _) h2
 have hlogy_pos:0<log (y:ℝ):=by linarith
 set α:ℝ:=1/log (y:ℝ)
 have hα_pos:0<α:=one_div_pos.mpr hlogy_pos
 have hexpand:∏ r∈Py,(1+h r)=∑ S∈Py.powerset,∏ r∈S,h r :=prod_one_add Py
 set Sle:=Py.powerset.filter (fun S=>∏ r∈S,r≤z)
 set Sgt:=Py.powerset.filter (fun S=>¬ ∏ r∈S,r≤z)
 have hsplit:∑ S∈Py.powerset,∏ r∈S,h r =(∑ S∈Sle,∏ r∈S,h r)+(∑ S∈Sgt,∏ r∈S,h r) :=(sum_filter_add_sum_filter_not Py.powerset (fun S=>∏ r∈S,r≤z) _).symm
 have hle_part:∑ S∈Sle,∏ r∈S,h r≤∑ l∈Lset,∏ r∈l.primeFactors,h r:=by
   have hinj:∑ S∈Sle,∏ r∈S,h r =∑ l∈Sle.image (fun S=>∏ r∈S,r),∏ r∈l.primeFactors,h r:=by
     rw [sum_image]
     · refine sum_congr rfl fun S hS=>?_
       have hSsub:S⊆Py:=mem_powerset.mp (mem_filter.mp hS).1
       have hSprime:∀ r∈S,r.Prime:=fun r hr=>(mem_filter.mp (hSsub hr)).2
       rw [Nat.primeFactors_prod hSprime]
     · intro S1 hS1 S2 hS2 heq
       have h1:∀ r∈S1,r.Prime:=fun r hr =>
         (mem_filter.mp (mem_powerset.mp (mem_filter.mp hS1).1 hr)).2
       have h2:∀ r∈S2,r.Prime:=fun r hr =>
         (mem_filter.mp (mem_powerset.mp (mem_filter.mp hS2).1 hr)).2
       have:=congrArg Nat.primeFactors heq
       rwa [Nat.primeFactors_prod h1,Nat.primeFactors_prod h2] at this
   rw [hinj]
   refine sum_le_sum_of_subset_of_nonneg ?_ ?_
   · intro l hl
     rcases mem_image.mp hl with ⟨S,hS,rfl⟩
     have hSsub:S⊆Py:=mem_powerset.mp (mem_filter.mp hS).1
     have hSle:∏ r∈S,r≤z:=(mem_filter.mp hS).2
     have hSprime:∀ r∈S,r.Prime:=fun r hr=>(mem_filter.mp (hSsub hr)).2
     simp only [Lset,mem_filter,mem_Icc]
     refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun r hr=>(hSprime r hr).ne_zero),hSle⟩,squarefree_prod_of_prime hSprime,?_⟩
     rw [Nat.primeFactors_prod hSprime]
     intro r hr;exact hPy_sub_Pset (hSsub hr)
   · intro l hl _
     refine prod_nonneg fun r hr=>?_
     have hrP:r∈Pset:=(mem_filter.mp hl).2.2 r hr
     simp only [Pset,mem_filter,mem_Ioc] at hrP;exact hh0 r hrP.2 hrP.1.1
 have hgt_part:∑ S∈Sgt,∏ r∈S,h r≤(1/2:ℝ)*∏ r∈Py,(1+h r):=by
   have hstep1:∑ S∈Sgt,∏ r∈S,h r ≤ (z:ℝ)^(-α)*∑ S∈Py.powerset,∏ r∈S,(h r*(r:ℝ)^α):=by
     rw [mul_sum]
     calc ∑ S∈Sgt,∏ r∈S,h r
         ≤ ∑ S∈Sgt,(z:ℝ)^(-α)*∏ r∈S,(h r*(r:ℝ)^α):=by
           refine sum_le_sum fun S hS=>?_
           have hSsub:S⊆Py:=mem_powerset.mp (mem_filter.mp hS).1
           have hSgt:z<∏ r∈S,r:=not_le.mp (mem_filter.mp hS).2
           have hprod_nn:0≤∏ r∈S,h r:=by
             refine prod_nonneg fun r hr=>?_
             have hrPy:=mem_filter.mp (hSsub hr)
             exact hh0 r hrPy.2 (mem_Ioc.mp hrPy.1).1
           have hrpow_prod:((∏ r∈S,r:ℕ):ℝ)^α=∏ r∈S,(r:ℝ)^α:=by rw [Nat.cast_prod,Real.finsetProd_rpow S _ (fun r _=>Nat.cast_nonneg r)]
           have h1_le:(1:ℝ)≤(z:ℝ)^(-α)*((∏ r∈S,r:ℕ):ℝ)^α:=by
             rw [Real.rpow_neg hz_pos.le,← div_eq_inv_mul,← div_rpow (Nat.cast_nonneg _) hz_pos.le]
             exact one_le_rpow ((one_le_div hz_pos).mpr (by exact_mod_cast hSgt.le)) hα_pos.le
           calc ∏ r∈S,h r
               = 1*∏ r∈S,h r:=(one_mul _).symm
             _≤((z:ℝ)^(-α)*((∏ r∈S,r:ℕ):ℝ)^α)*∏ r∈S,h r :=mul_le_mul_of_nonneg_right h1_le hprod_nn
             _=(z:ℝ)^(-α)*∏ r∈S,(h r*(r:ℝ)^α):=by
                 rw [hrpow_prod,prod_mul_distrib];ring
       _≤∑ S∈Py.powerset,(z:ℝ)^(-α)*∏ r∈S,(h r*(r:ℝ)^α):=by
           refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hS _=>?_
           refine mul_nonneg (rpow_nonneg hz_pos.le _) (prod_nonneg fun r hr=>?_)
           have hrPy:=mem_filter.mp (mem_powerset.mp hS hr)
           exact mul_nonneg (hh0 r hrPy.2 (mem_Ioc.mp hrPy.1).1) (rpow_nonneg (Nat.cast_nonneg _) _)
   have hprod_bound:∑ S∈Py.powerset,∏ r∈S,(h r*(r:ℝ)^α) ≤ (∏ r∈Py,(1+h r))*Real.exp (30*α*(log (y:ℝ)+C1)):=by
     rw [← prod_one_add Py]
     have hfactor:∀ r∈Py,1+h r*(r:ℝ)^α ≤ (1+h r)*Real.exp (30*α*(log (r:ℝ)/(r:ℝ))):=by
       intro r hr
       have hrPy:=mem_filter.mp hr
       have hrp:r.Prime:=hrPy.2
       have hrr0:r0<r:=(mem_Ioc.mp hrPy.1).1
       have hry:r≤y:=(mem_Ioc.mp hrPy.1).2
       have hr_pos:(0:ℝ)<(r:ℝ):=by exact_mod_cast hrp.pos
       have hhr0:0≤h r:=hh0 r hrp hrr0
       have hhr1:h r≤10/(r:ℝ):=hh1 r hrp hrr0
       have hlogr_nn:0≤log (r:ℝ):=log_nonneg (by exact_mod_cast hrp.one_le)
       have hlogr_le:log (r:ℝ)≤log (y:ℝ) :=log_le_log hr_pos (by exact_mod_cast hry)
       have ht0:0≤α*log (r:ℝ):=mul_nonneg hα_pos.le hlogr_nn
       have ht1:α*log (r:ℝ)≤1:=by
         dsimp only [α];rw [one_div_mul_eq_div,div_le_one hlogy_pos];exact hlogr_le
       have hrpow:(r:ℝ)^α≤1+3*(α*log (r:ℝ)):=by
         rw [Real.rpow_def_of_pos hr_pos,mul_comm];exact exp_le_one_add_three_mul ht0 ht1
       have h1:1+h r*(r:ℝ)^α≤(1+h r)*(1+3*α*h r*log (r:ℝ)):=by
         have:=mul_le_mul_of_nonneg_left hrpow hhr0
         nlinarith [mul_nonneg hhr0 ht0]
       have h2:1+3*α*h r*log (r:ℝ) ≤ Real.exp (30*α*(log (r:ℝ)/(r:ℝ))):=by
         calc 1+3*α*h r*log (r:ℝ)
             ≤ 1+30*α*(log (r:ℝ)/(r:ℝ)):=by
               have:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhr1 (by positivity:0≤3*α)) hlogr_nn
               linarith [show 3*α*(10/(r:ℝ))*log (r:ℝ) =30*α*(log (r:ℝ)/(r:ℝ)) by ring]
           _≤Real.exp (30*α*(log (r:ℝ)/(r:ℝ))):=by linarith [add_one_le_exp (30*α*(log (r:ℝ)/(r:ℝ)))]
       exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
     calc ∏ r∈Py,(1+h r*(r:ℝ)^α)
         ≤ ∏ r∈Py,((1+h r)*Real.exp (30*α*(log (r:ℝ)/(r:ℝ)))):=by
           refine prod_le_prod (fun r hr=>?_) hfactor
           have hrPy:=mem_filter.mp hr
           have hhr0:0≤h r:=hh0 r hrPy.2 (mem_Ioc.mp hrPy.1).1
           exact add_nonneg zero_le_one (mul_nonneg hhr0 (rpow_nonneg (Nat.cast_nonneg _) _))
       _=(∏ r∈Py,(1+h r)) *Real.exp (30*α*∑ r∈Py,log (r:ℝ)/(r:ℝ)):=by rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
       _≤(∏ r∈Py,(1+h r))*Real.exp (30*α*(log (y:ℝ)+C1)):=by
           refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ?_
           · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
             calc ∑ r∈Py,log (r:ℝ)/(r:ℝ)
                 ≤ ∑ r∈(Icc 1 y).filter Nat.Prime,log (r:ℝ)/(r:ℝ):=by
                   refine sum_le_sum_of_subset_of_nonneg ?_ fun r hr _=>?_
                   · intro r hr
                     simp only [Py,mem_filter,mem_Ioc,mem_Icc] at hr ⊢;exact ⟨⟨hr.2.one_le,hr.1.2⟩,hr.2⟩
                   · have hrp:=(mem_filter.mp hr).2
                     exact div_nonneg (log_nonneg (by exact_mod_cast hrp.one_le))
                       (Nat.cast_nonneg _)
               _≤log (y:ℝ)+C1:=hC1 y hy2
           · refine prod_nonneg fun r hr=>?_
             have hrPy:=mem_filter.mp hr
             linarith [hh0 r hrPy.2 (mem_Ioc.mp hrPy.1).1]
   have hz_neg:(z:ℝ)^(-α)≤Real.exp (-60):=by
     rw [Real.rpow_def_of_pos hz_pos]
     refine exp_le_exp.mpr ?_
     have h1:(y:ℝ)≤(z:ℝ)^((1:ℝ)/60):=Nat.floor_le (by positivity)
     have h2:log (y:ℝ)≤(1/60:ℝ)*log (z:ℝ):=by
       calc log (y:ℝ)≤log ((z:ℝ)^((1:ℝ)/60)) :=
             log_le_log hy_pos h1
         _=(1/60:ℝ)*log (z:ℝ):=by rw [log_rpow hz_pos]
     have h3:60≤log (z:ℝ)*α:=by
       dsimp only [α];rw [mul_one_div,le_div_iff₀ hlogy_pos];linarith
     linarith
   have hexp_half:Real.exp (-60)*Real.exp (30*α*(log (y:ℝ)+C1))≤1/2:=by
     rw [← exp_add]
     have hexp_arg:-60+30*α*(log (y:ℝ)+C1)≤-2:=by
       have h1:α*(log (y:ℝ)+C1)=1+C1/log (y:ℝ):=by
         dsimp only [α];field_simp
       have h2:C1/log (y:ℝ)≤1/2:=by
         rw [div_le_iff₀ hlogy_pos];linarith
       linarith
     have h2_le_exp2:(2:ℝ)≤Real.exp 2:=by
       have h1:(2:ℝ)≤Real.exp 1:=by linarith [add_one_le_exp (1:ℝ)]
       have hsq:Real.exp 2=Real.exp 1*Real.exp 1:=by rw [← exp_add];norm_num
       nlinarith
     calc Real.exp (-60+30*α*(log (y:ℝ)+C1))
         ≤ Real.exp (-2):=exp_le_exp.mpr hexp_arg
       _=(Real.exp 2)⁻¹:=exp_neg 2
       _≤(2:ℝ)⁻¹:=inv_anti₀ (by positivity) h2_le_exp2
       _=1/2:=by norm_num
   have hprod_nn:0≤∏ r∈Py,(1+h r):=by
     refine prod_nonneg fun r hr=>?_
     have hrPy:=mem_filter.mp hr
     linarith [hh0 r hrPy.2 (mem_Ioc.mp hrPy.1).1]
   calc ∑ S∈Sgt,∏ r∈S,h r
       ≤ (z:ℝ)^(-α)*∑ S∈Py.powerset,∏ r∈S,(h r*(r:ℝ)^α):=hstep1
     _≤Real.exp (-60)*((∏ r∈Py,(1+h r))*Real.exp (30*α*(log (y:ℝ)+C1))):=by
         refine mul_le_mul hz_neg hprod_bound ?_ (exp_pos _).le
         refine sum_nonneg fun S hS=>prod_nonneg fun r hr=>?_
         have hrPy:=mem_filter.mp (mem_powerset.mp hS hr)
         exact mul_nonneg (hh0 r hrPy.2 (mem_Ioc.mp hrPy.1).1) (rpow_nonneg (Nat.cast_nonneg _) _)
     _=(Real.exp (-60)*Real.exp (30*α*(log (y:ℝ)+C1)))*∏ r∈Py,(1+h r):=by ring
     _≤(1/2:ℝ)*∏ r∈Py,(1+h r) :=mul_le_mul_of_nonneg_right hexp_half hprod_nn
 linarith
private noncomputable def jacobiDirichletChar (N:ℕ) [NeZero N] (hN:1<N) : DirichletCharacter ℂ N where
 toFun x:=(jacobiSym (x.val:ℤ) N:ℂ)
 map_one':=by
   have:Fact (1<N):=⟨hN⟩
   simp [ZMod.val_one]
 map_mul' x y:=by
   have hmod:((x*y).val:ℤ)=((x.val:ℤ)*(y.val:ℤ)) % (N:ℤ):=by
     rw [ZMod.val_mul];push_cast;rfl
   rw [hmod,← jacobiSym.mod_left,jacobiSym.mul_left,Int.cast_mul]
 map_nonunit' x hx:=by
   have hnot:¬ Nat.Coprime x.val N:=by
     intro hcop
     apply hx
     have hunit:=(ZMod.isUnit_iff_coprime x.val N).mpr hcop
     rwa [ZMod.natCast_zmod_val] at hunit
   have hgcd:(x.val:ℤ).gcd N≠1:=by
     rw [Int.gcd_natCast_natCast];exact hnot
   rw [jacobiSym.eq_zero_iff_not_coprime.mpr hgcd,Int.cast_zero]
private lemma jacobiDirichletChar_apply_nat (N:ℕ) [NeZero N] (hN:1<N) (n:ℕ) : jacobiDirichletChar N hN (n:ZMod N)=(jacobiSym (n:ℤ) N:ℂ):=by
 change (jacobiSym (((n:ZMod N).val:ℕ):ℤ) N:ℂ)=(jacobiSym (n:ℤ) N:ℂ)
 rw [ZMod.val_natCast,Int.natCast_emod,← jacobiSym.mod_left]
private lemma jacobiDirichletChar_ne_one {N p:ℕ} [NeZero N] (hN:1<N) (hp:p.Prime) (hp_odd:p≠2) (hpd:p∣N) (hp2:¬ (p^2∣N)) : jacobiDirichletChar N hN≠1:=by
 set M:=N/p
 have hNM:N=p*M:=(Nat.mul_div_cancel' hpd).symm
 have hN0:N≠0:=NeZero.ne N
 have hp0:p≠0:=hp.ne_zero
 have hM0:M≠0:=by
   intro h;rw [h,mul_zero] at hNM;exact hN0 hNM
 have hnot_p_dvd_M:¬ (p∣M):=by
   rintro ⟨k,hk⟩
   apply hp2
   refine ⟨k,?_⟩
   rw [hNM,hk];ring
 have hcop:Nat.Coprime p M:=hp.coprime_iff_not_dvd.mpr hnot_p_dvd_M
 have:Fact p.Prime:=⟨hp⟩
 have hrc:ringChar (ZMod p)≠2:=by
   rw [ZMod.ringChar_zmod_n];exact hp_odd
 obtain ⟨a,ha⟩:=quadraticChar_exists_neg_one hrc
 have hja:jacobiSym (a.val:ℤ) p=-1:=by
   rw [← jacobiSym.legendreSym.to_jacobiSym]
   change quadraticChar (ZMod p) ((a.val:ℤ):ZMod p)=-1
   rw [Int.cast_natCast,ZMod.natCast_zmod_val];exact ha
 let x:ℕ:=(Nat.chineseRemainder hcop a.val 1).val
 have hx1:x ≡ a.val [MOD p]:=(Nat.chineseRemainder hcop a.val 1).2.1
 have hx2:x ≡ 1 [MOD M]:=(Nat.chineseRemainder hcop a.val 1).2.2
 have hjx_p:jacobiSym (x:ℤ) p=-1:=by
   have hmod:(x:ℤ) % (p:ℤ)=(a.val:ℤ) % (p:ℤ):=by
     exact_mod_cast hx1
   rw [jacobiSym.mod_left' hmod,hja]
 have hjx_M:jacobiSym (x:ℤ) M=1:=by
   have hmod:(x:ℤ) % (M:ℤ)=(1:ℤ) % (M:ℤ):=by
     exact_mod_cast hx2
   rw [jacobiSym.mod_left' hmod,jacobiSym.one_left]
 have hjx_N:jacobiSym (x:ℤ) N=-1:=by rw [hNM,jacobiSym.mul_right' (x:ℤ) hp0 hM0,hjx_p,hjx_M,mul_one]
 have hval:jacobiDirichletChar N hN (x:ZMod N)=(-1:ℂ):=by rw [jacobiDirichletChar_apply_nat,hjx_N,Int.cast_neg,Int.cast_one]
 intro h1;rw [h1] at hval
 by_cases hu:IsUnit (x:ZMod N)
 · rw [MulChar.one_apply hu] at hval
   norm_num at hval
 · rw [MulChar.map_nonunit _ hu] at hval
   norm_num at hval
private lemma sum_Ico_char_period {N:ℕ} [NeZero N] {χ:DirichletCharacter ℂ N} (hχ:χ≠1) (m:ℕ) : ∑ k∈Ico m (m+N),χ (k:ZMod N)=0:=by
 have hbij:∑ k∈Ico m (m+N),χ (k:ZMod N)=∑ z:ZMod N,χ z:=by
   refine sum_bij (fun k _=>(k:ZMod N)) (fun _ _=>mem_univ _) ?_ ?_ (fun _ _=>rfl)
   · intro k1 hk1 k2 hk2 heq
     simp only [mem_Ico] at hk1 hk2
     have hd1:k1-m<N:=by omega
     have hd2:k2-m<N:=by omega
     have hsub:((k1-m:ℕ):ZMod N)=((k2-m:ℕ):ZMod N):=by rw [Nat.cast_sub hk1.1,Nat.cast_sub hk2.1,heq]
     have hmod:=(ZMod.natCast_eq_natCast_iff' (k1-m) (k2-m) N).mp hsub
     rw [Nat.mod_eq_of_lt hd1,Nat.mod_eq_of_lt hd2] at hmod;omega
   · intro z _
     set r:=(z-(m:ZMod N)).val
     have hr:r<N:=ZMod.val_lt _
     refine ⟨m+r,mem_Ico.mpr ⟨Nat.le_add_right m r,by omega⟩,?_⟩
     rw [Nat.cast_add];dsimp only [r];rw [ZMod.natCast_zmod_val];ring
 rw [hbij];exact MulChar.sum_eq_zero_of_ne_one hχ
private lemma norm_sum_Ico_char_le {N:ℕ} [NeZero N] {χ:DirichletCharacter ℂ N} (hχ:χ≠1):∀ a b:ℕ,‖∑ k∈Ico a b,χ (k:ZMod N)‖≤(N:ℝ):=by
 have hNpos:0<N:=Nat.pos_of_ne_zero (NeZero.ne N)
 intro a b
 have hmain:∀ d:ℕ,∀ a b:ℕ,b-a=d→‖∑ k∈Ico a b,χ (k:ZMod N)‖≤(N:ℝ):=by
   intro d
   induction d using Nat.strongRecOn with
   | ind d ih =>
     intro a b hba
     by_cases hlt:d<N
     · calc ‖∑ k∈Ico a b,χ (k:ZMod N)‖
           ≤ ∑ k∈Ico a b,‖χ (k:ZMod N)‖:=norm_sum_le _ _
         _≤∑ _k∈Ico a b,(1:ℝ):=sum_le_sum fun k _=>χ.norm_le_one _
         _=((b-a:ℕ):ℝ):=by simp [Nat.card_Ico]
         _≤(N:ℝ):=by exact_mod_cast (hba.symm ▸ hlt.le)
     · have hge:N≤d:=not_lt.mp hlt
       have hab:a+N≤b:=by omega
       have hunion:Ico a b=Ico a (a+N)∪Ico (a+N) b :=(Ico_union_Ico_eq_Ico (Nat.le_add_right a N) hab).symm
       have hdisj:Disjoint (Ico a (a+N)) (Ico (a+N) b) :=Ico_disjoint_Ico_consecutive a (a+N) b
       rw [hunion,sum_union hdisj,sum_Ico_char_period hχ a,zero_add]
       exact ih (b-(a+N)) (by omega) (a+N) b rfl
 exact hmain (b-a) a b rfl
private lemma norm_sum_Icc_char_le {N:ℕ} [NeZero N] {χ:DirichletCharacter ℂ N} (hχ:χ≠1) (a b:ℕ):‖∑ k∈Icc a b,χ (k:ZMod N)‖≤(N:ℝ):=by
 have h:Icc a b=Ico a (b+1):=by
   ext k
   simp only [mem_Icc,mem_Ico];omega
 rw [h];exact norm_sum_Ico_char_le hχ a (b+1)
private lemma norm_LFunction_one_sub_sum_le {N:ℕ} [NeZero N] {χ:DirichletCharacter ℂ N} (hχ:χ≠1) {K:ℕ} (hK:1≤K) : ‖DirichletCharacter.LFunction χ 1 - ∑ k∈Icc 1 K,χ (k:ZMod N)/(k:ℂ)‖ ≤ (N:ℝ)/(K:ℝ):=by
 have hbound_s:∀ s:ℝ,1< s → ‖DirichletCharacter.LFunction χ (s:ℂ) - ∑ k∈Icc 1 K,χ (k:ZMod N)*(((k:ℝ)^(-s):ℝ):ℂ)‖ ≤ (N:ℝ)/(K:ℝ):=by
   intro s hs
   have hs_re:1<((s:ℂ).re):=by simpa using hs
   have hL:DirichletCharacter.LFunction χ (s:ℂ)=LSeries (fun n=>χ (n:ZMod N)) (s:ℂ) :=DirichletCharacter.LFunction_eq_LSeries χ hs_re
   have hsum:=(DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs_re).hasSum.tendsto_sum_nat
   have htend:Filter.Tendsto
       (fun M:ℕ=>‖(∑ k∈range M,LSeries.term (fun n=>χ (n:ZMod N)) (s:ℂ) k) - ∑ k∈Icc 1 K,χ (k:ZMod N)*(((k:ℝ)^(-s):ℝ):ℂ)‖)
       Filter.atTop
       (nhds ‖DirichletCharacter.LFunction χ (s:ℂ) - ∑ k∈Icc 1 K,χ (k:ZMod N)*(((k:ℝ)^(-s):ℝ):ℂ)‖):=by
     rw [hL];exact (hsum.sub tendsto_const_nhds).norm
   refine le_of_tendsto htend ?_
   filter_upwards [Filter.eventually_ge_atTop (K+2)] with M hM
   have hterm_eq:∀ k:ℕ,1≤k → LSeries.term (fun n=>χ (n:ZMod N)) (s:ℂ) k =χ (k:ZMod N)*(((k:ℝ)^(-s):ℝ):ℂ):=by
     intro k hk
     have hk0:k≠0:=by omega
     have hkpos:(0:ℝ)<(k:ℝ):=by exact_mod_cast hk
     rw [LSeries.term_of_ne_zero hk0,div_eq_mul_inv,← Complex.cpow_neg]
     congr 1
     have:=Complex.ofReal_cpow hkpos.le (-s)
     simpa using this.symm
   have hrange_eq:∑ k∈range M,LSeries.term (fun n=>χ (n:ZMod N)) (s:ℂ) k =∑ k∈Icc 1 (M-1),χ (k:ZMod N)*(((k:ℝ)^(-s):ℝ):ℂ):=by
     have hM1:1≤M:=by omega
     have hsplit:range M=insert 0 (Icc 1 (M-1)):=by
       ext k
       simp only [mem_range,mem_insert,mem_Icc];omega
     rw [hsplit,sum_insert (by simp),LSeries.term_zero,zero_add]
     refine sum_congr rfl fun k hk=>hterm_eq k (mem_Icc.mp hk).1
   rw [hrange_eq]
   have hunion:Icc 1 (M-1)=Icc 1 K∪Icc (K+1) (M-1):=by
     ext k
     simp only [mem_Icc,mem_union];omega
   have hdisj:Disjoint (Icc 1 K) (Icc (K+1) (M-1)):=by
     rw [disjoint_left]
     intro k hk1 hk2;simp only [mem_Icc] at hk1 hk2;omega
   rw [hunion,sum_union hdisj,add_sub_cancel_left]
   have hKM:K+1≤M-1:=by omega
   have htail:=norm_sum_Icc_mul_ofReal_antitone_le (E:=ℂ)
     (fun k=>χ (k:ZMod N)) (fun k=>(k:ℝ)^(-s)) hKM
     (fun n _=>norm_sum_Icc_char_le hχ (K+1) n)
     (rpow_nonneg (Nat.cast_nonneg _) _)
     (fun n hn=>by
       have hn1:(0:ℝ)<(n:ℝ):=by
         have:1≤n:=by have:=(mem_Ico.mp hn).1;omega
         exact_mod_cast this
       have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
       exact Real.rpow_le_rpow_of_nonpos hn1 hle (by linarith))
   have hboundK:((K+1:ℕ):ℝ)^(-s)≤1/(K:ℝ):=by
     have hK_pos:(0:ℝ)<(K:ℝ):=by exact_mod_cast hK
     have hK1_ge1:(1:ℝ)≤((K+1:ℕ):ℝ):=by
       have:1≤K+1:=by omega
       exact_mod_cast this
     calc ((K+1:ℕ):ℝ)^(-s)
         ≤ ((K+1:ℕ):ℝ)^(-1:ℝ) :=rpow_le_rpow_of_exponent_le hK1_ge1 (by linarith)
       _≤(K:ℝ)^(-1:ℝ) :=Real.rpow_le_rpow_of_nonpos hK_pos (by push_cast;linarith) (by norm_num)
       _=1/(K:ℝ):=by rw [Real.rpow_neg_one,one_div]
   calc ‖∑ k∈Icc (K+1) (M-1),χ (k:ZMod N)*(((k:ℝ)^(-s):ℝ):ℂ)‖
       = ‖∑ k∈Icc (K+1) (M-1),χ (k:ZMod N)*algebraMap ℝ ℂ ((k:ℝ)^(-s))‖:=rfl
     _≤(N:ℝ)*((K+1:ℕ):ℝ)^(-s):=htail
     _≤(N:ℝ)*(1/(K:ℝ)):=mul_le_mul_of_nonneg_left hboundK (Nat.cast_nonneg _)
     _=(N:ℝ)/(K:ℝ):=by ring
 have hcontL:ContinuousAt (fun s:ℝ=>DirichletCharacter.LFunction χ (s:ℂ)) 1 :=((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal).continuousAt
 have hcontS:ContinuousAt
     (fun s:ℝ=>∑ k∈Icc 1 K,χ (k:ZMod N)*(((k:ℝ)^(-s):ℝ):ℂ)) 1:=by
   exact tendsto_finsetSum (Icc 1 K) fun k hk=>by
     have hk_pos:(0:ℝ)<(k:ℝ):=by exact_mod_cast (mem_Icc.mp hk).1
     have hc1:ContinuousAt (fun s:ℝ=>(k:ℝ)^(-s)) 1 :=(Real.continuousAt_const_rpow hk_pos.ne').comp continuous_neg.continuousAt
     exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hc1)
 have hvalS:∑ k∈Icc 1 K,χ (k:ZMod N)*(((k:ℝ)^(-(1:ℝ)):ℝ):ℂ) =∑ k∈Icc 1 K,χ (k:ZMod N)/(k:ℂ):=by
   refine sum_congr rfl fun k _=>?_
   rw [Real.rpow_neg_one,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv]
 have htend1:Filter.Tendsto
     (fun s:ℝ=>‖DirichletCharacter.LFunction χ (s:ℂ) - ∑ k∈Icc 1 K,χ (k:ZMod N)*(((k:ℝ)^(-s):ℝ):ℂ)‖)
     (nhdsWithin 1 (Set.Ioi 1))
     (nhds ‖DirichletCharacter.LFunction χ 1 - ∑ k∈Icc 1 K,χ (k:ZMod N)/(k:ℂ)‖):=by
   have h:=((hcontL.sub hcontS).norm).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 1))
   simpa [hvalS] using h
 have:Filter.NeBot (nhdsWithin (1:ℝ) (Set.Ioi 1)) :=nhdsWithin_Ioi_neBot (le_refl (1:ℝ))
 refine le_of_tendsto htend1 ?_
 filter_upwards [self_mem_nhdsWithin] with s hs
 exact hbound_s s hs
private lemma log_div_antitone {x y:ℝ} (hx:Real.exp 1≤x) (hxy:x≤y) : log y/y≤log x/x:=by
 have hx_pos:0<x:=lt_of_lt_of_le (exp_pos 1) hx
 have hy_pos:0<y:=lt_of_lt_of_le hx_pos hxy
 have hlogx:1≤log x:=by
   calc (1:ℝ)=log (Real.exp 1):=(log_exp 1).symm
     _≤log x:=log_le_log (exp_pos 1) hx
 have h1:x*log (y/x)≤y-x:=by
   have hlog:=log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
   calc x*log (y/x)≤x*(y/x-1):=mul_le_mul_of_nonneg_left hlog hx_pos.le
     _=y-x:=by field_simp
 rw [log_div hy_pos.ne' hx_pos.ne'] at h1
 have h2:y-x≤(y-x)*log x:=by nlinarith
 have h3:x*log y≤y*log x:=by nlinarith
 rw [div_le_div_iff₀ hy_pos hx_pos];linarith
private lemma norm_sum_char_log_div_le {N:ℕ} [NeZero N] {χ:DirichletCharacter ℂ N} (hχ:χ≠1) {y:ℕ} (hy:1≤y) : ‖∑ n∈Icc 1 y,χ (n:ZMod N)*((log (n:ℝ)/(n:ℝ):ℝ):ℂ)‖ ≤ log 2/2+(N:ℝ)*(log 3/3):=by
 have hlog2_nn:0≤log 2/2:=div_nonneg (log_nonneg (by norm_num)) (by norm_num)
 have hlog3_nn:0≤log 3/3:=div_nonneg (log_nonneg (by norm_num)) (by norm_num)
 have hterm3_nn:0≤(N:ℝ)*(log 3/3):=mul_nonneg (Nat.cast_nonneg _) hlog3_nn
 by_cases hy1:y=1
 · subst hy1
   simp only [Icc_self,sum_singleton,Nat.cast_one,log_one,zero_div,Complex.ofReal_zero,mul_zero,norm_zero];linarith
 by_cases hy2:y=2
 · subst hy2
   have h12:Icc 1 2={1,2}:=by decide
   rw [h12,sum_pair (by decide:(1:ℕ)≠2)]
   simp only [Nat.cast_one,log_one,zero_div,Complex.ofReal_zero,mul_zero,zero_add,Nat.cast_ofNat]
   have hnorm:‖χ ((2:ℕ):ZMod N)*((log 2/2:ℝ):ℂ)‖≤log 2/2:=by
     calc ‖χ ((2:ℕ):ZMod N)*((log 2/2:ℝ):ℂ)‖
         = ‖χ ((2:ℕ):ZMod N)‖*‖((log 2/2:ℝ):ℂ)‖:=norm_mul _ _
       _≤1*‖((log 2/2:ℝ):ℂ)‖:=by gcongr;exact χ.norm_le_one _
       _=log 2/2:=by rw [one_mul,Complex.norm_real,norm_of_nonneg hlog2_nn]
   linarith
 have hy3:3≤y:=by omega
 have hunion:Icc 1 y=Icc 1 2∪Icc 3 y:=by
   ext k
   simp only [mem_Icc,mem_union];omega
 have hdisj:Disjoint (Icc 1 2) (Icc 3 y):=by
   rw [disjoint_left]
   intro k hk1 hk2;simp only [mem_Icc] at hk1 hk2;omega
 rw [hunion,sum_union hdisj]
 have hpart1:‖∑ n∈Icc (1:ℕ) 2,χ (n:ZMod N)*((log (n:ℝ)/(n:ℝ):ℝ):ℂ)‖ ≤ log 2/2:=by
   have h12:Icc (1:ℕ) 2={1,2}:=by decide
   rw [h12,sum_pair (by decide:(1:ℕ)≠2)]
   simp only [Nat.cast_one,log_one,zero_div,Complex.ofReal_zero,mul_zero,zero_add,Nat.cast_ofNat]
   calc ‖χ ((2:ℕ):ZMod N)*((log 2/2:ℝ):ℂ)‖
       = ‖χ ((2:ℕ):ZMod N)‖*‖((log 2/2:ℝ):ℂ)‖:=norm_mul _ _
     _≤1*‖((log 2/2:ℝ):ℂ)‖:=by gcongr;exact χ.norm_le_one _
     _=log 2/2:=by rw [one_mul,Complex.norm_real,norm_of_nonneg hlog2_nn]
 have hpart2:‖∑ n∈Icc 3 y,χ (n:ZMod N)*((log (n:ℝ)/(n:ℝ):ℝ):ℂ)‖ ≤ (N:ℝ)*(log 3/3):=by
   have h:=norm_sum_Icc_mul_ofReal_antitone_le (E:=ℂ)
     (fun k=>χ (k:ZMod N)) (fun k=>log (k:ℝ)/(k:ℝ)) hy3
     (fun n _=>norm_sum_Icc_char_le hχ 3 n)
     (div_nonneg (log_nonneg (by exact_mod_cast hy)) (Nat.cast_nonneg _))
     (fun n hn=>by
       have hn3:3≤n:=(mem_Ico.mp hn).1
       have hexp:Real.exp 1≤(n:ℝ):=by
         have h1:Real.exp 1≤3:=le_trans Real.exp_one_lt_d9.le (by norm_num)
         exact le_trans h1 (by exact_mod_cast hn3)
       exact log_div_antitone hexp (by push_cast;linarith))
   simpa only [Complex.coe_algebraMap,Nat.cast_ofNat] using h
 exact (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
private lemma sum_char_log_div_eq_conv {N:ℕ} (χ:DirichletCharacter ℂ N) (y:ℕ) : ∑ n∈Icc 1 y,χ (n:ZMod N)*((log (n:ℝ)/(n:ℝ):ℝ):ℂ) =∑ a∈Icc 1 y,(χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)) *(∑ b∈Icc 1 (y/a),χ (b:ZMod N)/(b:ℂ)):=by
 have h1:∑ n∈Icc 1 y,χ (n:ZMod N)*((log (n:ℝ)/(n:ℝ):ℝ):ℂ) =∑ n∈Icc 1 y,∑ a∈n.divisors,χ (n:ZMod N)*((vonMangoldt a/(n:ℝ):ℝ):ℂ):=by
   refine sum_congr rfl fun n _=>?_
   rw [← ArithmeticFunction.vonMangoldt_sum (n:=n),sum_div,Complex.ofReal_sum,mul_sum]
 rw [h1,sum_sigma']
 have h2:∑ a∈Icc 1 y,(χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)) *(∑ b∈Icc 1 (y/a),χ (b:ZMod N)/(b:ℂ)) =∑ p∈(Icc 1 y).sigma (fun a=>Icc 1 (y/a)),(χ (p.1:ZMod N)*((vonMangoldt p.1/(p.1:ℝ):ℝ):ℂ)) *(χ (p.2:ZMod N)/(p.2:ℂ)):=by
   rw [sum_sigma]
   refine sum_congr rfl fun a _=>?_
   rw [mul_sum]
 rw [h2]
 refine sum_bij (fun p _=>⟨p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_
 · rintro ⟨n,a⟩ hp
   simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at hp ⊢
   rcases hp with ⟨⟨hn1,hny⟩,⟨han,hn0⟩⟩
   have ha_pos:0<a:=Nat.pos_of_dvd_of_pos han (Nat.pos_of_ne_zero hn0)
   have hay:a≤y:=(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) han).trans hny
   refine ⟨⟨ha_pos,hay⟩,⟨?_,Nat.div_le_div_right hny⟩⟩
   exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) han) ha_pos
 · rintro ⟨n1,a1⟩ hp1 ⟨n2,a2⟩ hp2 heq
   simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
   rcases heq with ⟨rfl,hdiv⟩
   simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at hp1 hp2
   have h1:n1=a1*(n1/a1):=(Nat.mul_div_cancel' hp1.2.1).symm
   have h2:n2=a1*(n2/a1):=(Nat.mul_div_cancel' hp2.2.1).symm
   have hneq:n1=n2:=by rw [h1,h2,hdiv]
   subst hneq;rfl
 · rintro ⟨a,b⟩ hab
   simp only [mem_sigma,mem_Icc] at hab
   rcases hab with ⟨⟨ha1,hay⟩,⟨hb1,hby⟩⟩
   refine ⟨⟨a*b,a⟩,?_,?_⟩
   · simp only [mem_sigma,mem_Icc,Nat.mem_divisors]
     refine ⟨⟨Nat.mul_pos ha1 hb1,?_⟩,dvd_mul_right a b,(Nat.mul_pos ha1 hb1).ne'⟩
     exact (Nat.mul_le_mul_left a hby).trans (Nat.mul_div_le y a)
   · simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and]
     exact Nat.mul_div_cancel_left b ha1
 · rintro ⟨n,a⟩ hp
   simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at hp
   rcases hp with ⟨⟨hn1,_⟩,⟨han,hn0⟩⟩
   have hmul:a*(n/a)=n:=Nat.mul_div_cancel' han
   have hχ_mul:χ (n:ZMod N)=χ (a:ZMod N)*χ ((n/a:ℕ):ZMod N):=by
     conv_lhs=>rw [← hmul]
     rw [Nat.cast_mul,map_mul]
   have hcast_mul:(n:ℂ)=(a:ℂ)*((n/a:ℕ):ℂ):=by
     exact_mod_cast hmul.symm
   rw [hχ_mul];push_cast;rw [hcast_mul];ring
theorem sum_prime_jacobi_div_bound (D:ℤ) (hD_pos:0<D) (hD_mod4:D % 4=1) (p:ℕ) (hp:p.Prime) (hp_odd:p≠2) (hpd:(p:ℤ)∣D) (hp2:¬ ((p:ℤ)^2∣D)) : ∃ C:ℝ,∀ y:ℕ,2≤y →
     |∑ r∈(Icc 1 y).filter Nat.Prime,(jacobiSym D r:ℝ)/(r:ℝ)|≤C:=by
 set N:=D.natAbs
 have hND:(N:ℤ)=D:=Int.natAbs_of_nonneg hD_pos.le
 have hN_pos:0<N:=by
   have:(0:ℤ)<(N:ℤ):=hND.symm ▸ hD_pos
   exact_mod_cast this
 have:NeZero N:=⟨hN_pos.ne'⟩
 have hpd_nat:p∣N:=by
   rw [← Int.natCast_dvd_natCast,hND];exact hpd
 have hp2_nat:¬ (p^2∣N):=by
   intro h
   apply hp2
   rw [← hND]
   exact_mod_cast h
 have hN_gt1:1<N:=lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hN_pos hpd_nat)
 have hN_mod4:N % 4=1:=by
   have:((N % 4:ℕ):ℤ)=1:=by
     rw [Int.natCast_emod,hND];exact hD_mod4
   exact_mod_cast this
 set χ:=jacobiDirichletChar N hN_gt1
 have hχ_ne1:χ≠1:=jacobiDirichletChar_ne_one hN_gt1 hp hp_odd hpd_nat hp2_nat
 have hL_ne0:DirichletCharacter.LFunction χ 1≠0 :=DirichletCharacter.LFunction_apply_one_ne_zero hχ_ne1
 have hL_pos:0<‖DirichletCharacter.LFunction χ 1‖:=norm_pos_iff.mpr hL_ne0
 set B_lhs:ℝ:=log 2/2+(N:ℝ)*(log 3/3)
 set B_err:ℝ:=2*(N:ℝ)*(log 4+4)
 set C1:ℝ:=(B_lhs+B_err)/‖DirichletCharacter.LFunction χ 1‖
 have hvm_bound:∀ y:ℕ,1≤y → ‖∑ a∈Icc 1 y,χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)‖ ≤ C1:=by
   intro y hy
   set E:ℕ→ℂ:=fun K =>
     DirichletCharacter.LFunction χ 1 - ∑ b∈Icc 1 K,χ (b:ZMod N)/(b:ℂ)
   have hconv:=sum_char_log_div_eq_conv χ y
   have hsplit : DirichletCharacter.LFunction χ 1 *(∑ a∈Icc 1 y,χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)) =(∑ n∈Icc 1 y,χ (n:ZMod N)*((log (n:ℝ)/(n:ℝ):ℝ):ℂ)) +∑ a∈Icc 1 y,(χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ))*E (y/a):=by
     rw [hconv,mul_sum,← sum_add_distrib]
     refine sum_congr rfl fun a _=>?_
     dsimp only [E];ring
   have herr : ‖∑ a∈Icc 1 y,(χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ))*E (y/a)‖ ≤ B_err:=by
     have hy_pos:(0:ℝ)<(y:ℝ):=by exact_mod_cast hy
     calc ‖∑ a∈Icc 1 y,
           (χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ))*E (y/a)‖
         ≤ ∑ a∈Icc 1 y,‖(χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)) *E (y/a)‖:=norm_sum_le _ _
       _≤∑ a∈Icc 1 y,(2*(N:ℝ)/(y:ℝ))*vonMangoldt a:=by
           refine sum_le_sum fun a ha=>?_
           have ha1:1≤a:=(mem_Icc.mp ha).1
           have hay:a≤y:=(mem_Icc.mp ha).2
           have ha_pos:(0:ℝ)<(a:ℝ):=by exact_mod_cast ha1
           have hq1:1≤y/a:=Nat.div_pos hay ha1
           have hq_pos:(0:ℝ)<((y/a:ℕ):ℝ):=by exact_mod_cast hq1
           have hq_bound:(1:ℝ)/((y/a:ℕ):ℝ)≤2*(a:ℝ)/(y:ℝ):=by
             have hlt:y<a*(y/a+1):=by
               have:=Nat.div_add_mod y a
               have:=Nat.mod_lt y ha1
               nlinarith
             have hle2:y≤2*a*(y/a):=by nlinarith
             have hle2':(y:ℝ)≤2*(a:ℝ)*((y/a:ℕ):ℝ):=by exact_mod_cast hle2
             rw [div_le_div_iff₀ hq_pos hy_pos];linarith
           have hE:=norm_LFunction_one_sub_sum_le hχ_ne1 hq1
           have hvm_nn:0≤vonMangoldt a/(a:ℝ) :=div_nonneg ArithmeticFunction.vonMangoldt_nonneg ha_pos.le
           calc ‖(χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)) *
                 E (y/a)‖
               = ‖χ (a:ZMod N)‖*‖((vonMangoldt a/(a:ℝ):ℝ):ℂ)‖ *‖E (y/a)‖:=by rw [norm_mul,norm_mul]
             _≤1*(vonMangoldt a/(a:ℝ))*((N:ℝ)/((y/a:ℕ):ℝ)):=by
                 rw [Complex.norm_real,norm_of_nonneg hvm_nn]
                 refine mul_le_mul (mul_le_mul (χ.norm_le_one _) le_rfl hvm_nn zero_le_one) hE
                   (norm_nonneg _) (by positivity)
             _=vonMangoldt a/(a:ℝ)*(N:ℝ)*(1/((y/a:ℕ):ℝ)):=by ring
             _≤vonMangoldt a/(a:ℝ)*(N:ℝ)*(2*(a:ℝ)/(y:ℝ)):=by
                 refine mul_le_mul_of_nonneg_left hq_bound (by positivity)
             _=(2*(N:ℝ)/(y:ℝ))*vonMangoldt a:=by field_simp
       _=(2*(N:ℝ)/(y:ℝ))*∑ a∈Icc 1 y,vonMangoldt a:=by rw [← mul_sum]
       _=(2*(N:ℝ)/(y:ℝ))*Chebyshev.psi (y:ℝ):=by
           congr 1
           unfold Chebyshev.psi;rw [Nat.floor_natCast]
           refine sum_congr ?_ fun _ _=>rfl
           ext k
           simp only [mem_Icc,mem_Ioc];omega
       _≤(2*(N:ℝ)/(y:ℝ))*((log 4+4)*(y:ℝ)):=by
           refine mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hy_pos.le) (by positivity)
       _=B_err:=by
           dsimp only [B_err];field_simp
   have hmul_le:‖DirichletCharacter.LFunction χ 1‖ *‖∑ a∈Icc 1 y,χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)‖ ≤ B_lhs+B_err:=by
     rw [← norm_mul,hsplit];exact (norm_add_le _ _).trans (add_le_add (norm_sum_char_log_div_le hχ_ne1 hy) herr)
   dsimp only [C1];rw [le_div_iff₀ hL_pos,mul_comm];exact hmul_le
 obtain ⟨C0,_,hC0⟩:=sum_vonMangoldt_not_prime_div_le
 set C2:ℝ:=C1+C0+log 2
 have hC2_bound:∀ y:ℕ,2≤y →
     |∑ r∈(Icc 1 y).filter Nat.Prime,(jacobiSym D r:ℝ)*log (r:ℝ)/(r:ℝ)|≤C2:=by
   intro y hy
   have hy1:1≤y:=le_trans (by decide) hy
   have hsplit_vm : ∑ a∈Icc 1 y,χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ) =(∑ r∈(Icc 1 y).filter Nat.Prime,χ (r:ZMod N)*((log (r:ℝ)/(r:ℝ):ℝ):ℂ)) +(∑ a∈(Icc 1 y).filter (fun a=>¬ a.Prime),χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)):=by
     rw [← sum_filter_add_sum_filter_not (Icc 1 y) Nat.Prime]
     congr 1
     refine sum_congr rfl fun r hr=>?_
     rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hr).2]
   have hnot_prime : ‖∑ a∈(Icc 1 y).filter (fun a=>¬ a.Prime),χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)‖≤C0:=by
     calc ‖∑ a∈(Icc 1 y).filter (fun a=>¬ a.Prime),
           χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)‖
         ≤ ∑ a∈(Icc 1 y).filter (fun a=>¬ a.Prime),‖χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)‖ :=norm_sum_le _ _
       _≤∑ a∈(Icc 1 y).filter (fun a=>¬ a.Prime),vonMangoldt a/(a:ℝ):=by
           refine sum_le_sum fun a ha=>?_
           have hnn:0≤vonMangoldt a/(a:ℝ) :=div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
           rw [norm_mul,Complex.norm_real,norm_of_nonneg hnn]
           calc ‖χ (a:ZMod N)‖*(vonMangoldt a/(a:ℝ))
               ≤ 1*(vonMangoldt a/(a:ℝ)) :=mul_le_mul_of_nonneg_right (χ.norm_le_one _) hnn
             _=vonMangoldt a/(a:ℝ):=one_mul _
       _≤C0:=hC0 y
   have hprime_char : ‖∑ r∈(Icc 1 y).filter Nat.Prime,χ (r:ZMod N)*((log (r:ℝ)/(r:ℝ):ℝ):ℂ)‖≤C1+C0:=by
     have heq : ∑ r∈(Icc 1 y).filter Nat.Prime,χ (r:ZMod N)*((log (r:ℝ)/(r:ℝ):ℝ):ℂ) =(∑ a∈Icc 1 y,χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ)) - ∑ a∈(Icc 1 y).filter (fun a=>¬ a.Prime),χ (a:ZMod N)*((vonMangoldt a/(a:ℝ):ℝ):ℂ):=by rw [hsplit_vm];ring
     rw [heq];exact (norm_sub_le _ _).trans (add_le_add (hvm_bound y hy1) hnot_prime)
   have hdiff_jac : ‖(∑ r∈(Icc 1 y).filter Nat.Prime,(((jacobiSym D r:ℝ)*log (r:ℝ)/(r:ℝ):ℝ):ℂ)) - (∑ r∈(Icc 1 y).filter Nat.Prime,χ (r:ZMod N)*((log (r:ℝ)/(r:ℝ):ℝ):ℂ))‖≤log 2:=by
     rw [← sum_sub_distrib]
     have hterm_zero:∀ r∈(Icc 1 y).filter Nat.Prime,r≠2 → (((jacobiSym D r:ℝ)*log (r:ℝ)/(r:ℝ):ℝ):ℂ) - χ (r:ZMod N)*((log (r:ℝ)/(r:ℝ):ℝ):ℂ)=0:=by
       intro r hr hr2
       have hrp:r.Prime:=(mem_filter.mp hr).2
       have hrodd:Odd r:=hrp.odd_of_ne_two hr2
       have hqr:jacobiSym D r=jacobiSym (r:ℤ) N:=by
         rw [← hND];exact jacobiSym.quadratic_reciprocity_one_mod_four hN_mod4 hrodd
       have hχr:χ (r:ZMod N)=((jacobiSym D r:ℝ):ℂ):=by
         rw [jacobiDirichletChar_apply_nat,← hqr]
         norm_cast
       rw [hχr];push_cast;ring
     have h2mem:2∈(Icc 1 y).filter Nat.Prime :=mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hy⟩,Nat.prime_two⟩
     rw [sum_eq_single 2 (fun r hr hr2=>hterm_zero r hr hr2) (fun h=>absurd h2mem h)]
     have hsub_eq : (((jacobiSym D 2:ℝ)*log ((2:ℕ):ℝ)/((2:ℕ):ℝ):ℝ):ℂ) - χ ((2:ℕ):ZMod N)*((log ((2:ℕ):ℝ)/((2:ℕ):ℝ):ℝ):ℂ) =(((jacobiSym D 2:ℝ):ℂ) - χ ((2:ℕ):ZMod N))*((log 2/2:ℝ):ℂ):=by
       push_cast;ring
     rw [hsub_eq,norm_mul]
     have hjac2:‖((jacobiSym D 2:ℝ):ℂ)‖≤1:=by
       rw [Complex.norm_real,norm_eq_abs]
       rcases jacobiSym.trichotomy D 2 with h | h | h <;> simp [h]
     have hdiff2:‖((jacobiSym D 2:ℝ):ℂ) - χ ((2:ℕ):ZMod N)‖≤2:=by
       calc ‖((jacobiSym D 2:ℝ):ℂ) - χ ((2:ℕ):ZMod N)‖
           ≤ ‖((jacobiSym D 2:ℝ):ℂ)‖+‖χ ((2:ℕ):ZMod N)‖:=norm_sub_le _ _
         _≤1+1:=add_le_add hjac2 (χ.norm_le_one _)
         _=2:=by norm_num
     have hlog2_nn:0≤log 2/2:=div_nonneg (log_nonneg (by norm_num)) (by norm_num)
     rw [Complex.norm_real,norm_of_nonneg hlog2_nn]
     calc ‖((jacobiSym D 2:ℝ):ℂ) - χ ((2:ℕ):ZMod N)‖*(log 2/2)
         ≤ 2*(log 2/2):=mul_le_mul_of_nonneg_right hdiff2 hlog2_nn
       _=log 2:=by ring
   have hnorm_jac : ‖∑ r∈(Icc 1 y).filter Nat.Prime,(((jacobiSym D r:ℝ)*log (r:ℝ)/(r:ℝ):ℝ):ℂ)‖≤C2:=by
     have heq : ∑ r∈(Icc 1 y).filter Nat.Prime,(((jacobiSym D r:ℝ)*log (r:ℝ)/(r:ℝ):ℝ):ℂ) =((∑ r∈(Icc 1 y).filter Nat.Prime,(((jacobiSym D r:ℝ)*log (r:ℝ)/(r:ℝ):ℝ):ℂ)) - (∑ r∈(Icc 1 y).filter Nat.Prime,χ (r:ZMod N)*((log (r:ℝ)/(r:ℝ):ℝ):ℂ))) +(∑ r∈(Icc 1 y).filter Nat.Prime,χ (r:ZMod N)*((log (r:ℝ)/(r:ℝ):ℝ):ℂ)):=by ring
     rw [heq]
     have:=(norm_add_le _ _).trans (add_le_add hdiff_jac hprime_char)
     linarith
   rw [← Complex.ofReal_sum,Complex.norm_real,norm_eq_abs] at hnorm_jac;exact hnorm_jac
 refine ⟨C2/log 2,fun y hy=>?_⟩
 let a:ℕ→ℝ:=fun k=>if k.Prime then (jacobiSym D k:ℝ)*log (k:ℝ)/(k:ℝ) else 0
 let b:ℕ→ℝ:=fun k=>1/log (k:ℝ)
 have hS:∀ n:ℕ,2≤n → ∑ k∈Icc 2 n,a k =∑ r∈(Icc 1 n).filter Nat.Prime,(jacobiSym D r:ℝ)*log (r:ℝ)/(r:ℝ):=by
   intro n _;rw [sum_filter]
   have hsub:(∑ k∈Icc 1 n,
         if k.Prime then (jacobiSym D k:ℝ)*log (k:ℝ)/(k:ℝ) else 0) =
       (if Nat.Prime 1 then (jacobiSym D 1:ℝ)*log ((1:ℕ):ℝ)/((1:ℕ):ℝ) else 0) +∑ k∈Icc 2 n,
           if k.Prime then (jacobiSym D k:ℝ)*log (k:ℝ)/(k:ℝ) else 0:=by
     have:Icc 1 n=insert 1 (Icc 2 n):=by
       ext k
       simp only [mem_Icc,mem_insert];omega
     rw [this,sum_insert (by simp)]
   rw [hsub,if_neg Nat.not_prime_one,zero_add]
 have hlhs:∑ r∈(Icc 1 y).filter Nat.Prime,(jacobiSym D r:ℝ)/(r:ℝ) =∑ k∈Icc 2 y,a k*b k:=by
   rw [sum_filter]
   have hsub:(∑ k∈Icc 1 y,if k.Prime then (jacobiSym D k:ℝ)/(k:ℝ) else 0) =(if Nat.Prime 1 then (jacobiSym D 1:ℝ)/((1:ℕ):ℝ) else 0) +∑ k∈Icc 2 y,if k.Prime then (jacobiSym D k:ℝ)/(k:ℝ) else 0:=by
     have:Icc 1 y=insert 1 (Icc 2 y):=by
       ext k
       simp only [mem_Icc,mem_insert];omega
     rw [this,sum_insert (by simp)]
   rw [hsub,if_neg Nat.not_prime_one,zero_add]
   refine sum_congr rfl fun k _=>?_
   simp only [a,b]
   split_ifs with hkp
   · have hlogk:log (k:ℝ)≠0 :=(log_pos (by exact_mod_cast hkp.one_lt)).ne'
     field_simp
   · ring
 rw [hlhs]
 have habel:=norm_sum_Icc_mul_ofReal_antitone_le (E:=ℝ) a b hy
   (fun n hn=>by
     have hn2:2≤n:=(mem_Icc.mp hn).1
     rw [hS n hn2,norm_eq_abs]
     exact hC2_bound n hn2)
   (by
     dsimp only [b]
     exact one_div_nonneg.mpr (log_nonneg (by exact_mod_cast (le_trans (by decide:1≤2) hy))))
   (fun n hn=>by
     have hn2:2≤n:=(mem_Ico.mp hn).1
     have hlogn_pos:0<log (n:ℝ) :=log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide:1<2) hn2))
     dsimp only [b]
     exact one_div_le_one_div_of_le hlogn_pos
       (log_le_log (by positivity) (by push_cast;linarith)))
 rw [norm_eq_abs] at habel
 have hrhs:C2*b 2=C2/log 2:=by
   dsimp only [b];push_cast;ring
 exact habel.trans_eq hrhs
end MertensHelper
namespace DensityHelper
noncomputable def ReducedForms (Δ:ℤ):Finset (ℤ × ℤ × ℤ) :=((Icc (-Δ) Δ) ×ˢ ((Icc (-Δ) Δ) ×ˢ (Icc (-Δ) Δ))).filter
   (fun f=>f.1≠0∧f.2.1^2-4*f.1*f.2.2=Δ)
def SL2 (r:ℕ) [NeZero r]:Finset (ZMod r × ZMod r × ZMod r × ZMod r) :=(univ:Finset (ZMod r × ZMod r × ZMod r × ZMod r)).filter
   (fun g=>g.1*g.2.2.2-g.2.1*g.2.2.1=1)
def badMod (p:ℕ) (σ A B C:ℤ) (r:ℕ) (g:ZMod r × ZMod r × ZMod r × ZMod r):Prop :=
 let a:=g.1
 let b:=g.2.1
 let c:=g.2.2.1
 let d:=g.2.2.2
 let w1:=(A:ZMod r)*a^2+(B:ZMod r)*a*c+(C:ZMod r)*c^2
 let w2:=(A:ZMod r)*b^2+(B:ZMod r)*b*d+(C:ZMod r)*d^2
 let t:=2*(A:ZMod r)*a*b+(B:ZMod r)*(a*d+b*c)+2*(C:ZMod r)*c*d
 w1=0∨w2=0∨t+(p:ZMod r)=0 ∨((p:ZMod r)+1)*t-(p:ZMod r)^2+(p:ZMod r)=0 ∨((p:ZMod r)-1)*t-(p:ZMod r)^2-(p:ZMod r)=0 ∨t^2-(((p:ℤ)^2+4*σ:ℤ):ZMod r)=0
instance instDecidablePredBadMod (p:ℕ) (σ A B C:ℤ) (r:ℕ) : DecidablePred (badMod p σ A B C r):=by
 intro g
 unfold badMod
 infer_instance
private lemma card_ne_zero_zmod (r:ℕ) [NeZero r] : ((univ:Finset (ZMod r)).filter (fun x=>x≠0)).card=r-1:=by
 have h1:((univ:Finset (ZMod r)).filter (fun x=>x=0)).card=1:=by
   have hset:(univ:Finset (ZMod r)).filter (fun x=>x=0)={0}:=by
     ext x
     simp
   rw [hset,card_singleton]
 have hsum:=card_filter_add_card_filter_not
   (s:=(univ:Finset (ZMod r))) (p:=fun x:ZMod r=>x=0)
 rw [h1,card_univ,ZMod.card] at hsum
 have heq:(univ:Finset (ZMod r)).filter (fun x=>x≠0) =(univ:Finset (ZMod r)).filter (fun x=>¬ x=0):=by ext x;simp [ne_eq]
 rw [heq];omega
theorem sl2_card_prime (r:ℕ) [Fact r.Prime]:(SL2 r).card=r*(r^2-1):=by
 have hr:r.Prime:=Fact.out
 have hsplit:=(card_filter_add_card_filter_not (s:=SL2 r) (p:=fun g:ZMod r × ZMod r × ZMod r × ZMod r=>g.1=0)).symm
 have h0:((SL2 r).filter (fun g=>g.1=0)).card=(r-1)*r:=by
   let T0:Finset (ZMod r × ZMod r) :=((univ:Finset (ZMod r)).filter (fun b=>b≠0)) ×ˢ (univ:Finset (ZMod r))
   have hT0:T0.card=(r-1)*r:=by simp [T0,card_product,card_ne_zero_zmod,ZMod.card]
   rw [← hT0]
   refine card_bij (fun g _=>(g.2.1,g.2.2.2)) ?_ ?_ ?_
   · intro g hg
     simp only [SL2,mem_filter,mem_univ,true_and] at hg
     rcases hg with ⟨hdet,ha0⟩
     rw [ha0] at hdet
     have hb0:g.2.1≠0:=by
       intro hb;rw [hb] at hdet;norm_num at hdet
     simp [T0,hb0]
   · intro g1 hg1 g2 hg2 heq
     simp only [SL2,mem_filter,mem_univ,true_and] at hg1 hg2;simp only [Prod.mk.injEq] at heq
     rcases g1 with ⟨a1,b1,c1,d1⟩
     rcases g2 with ⟨a2,b2,c2,d2⟩
     simp only at hg1 hg2 heq
     rcases hg1 with ⟨hdet1,ha1⟩
     rcases hg2 with ⟨hdet2,ha2⟩
     rcases heq with ⟨hb,hd⟩
     subst ha1 ha2 hb hd
     have hb0:b1≠0:=by
       intro h0b;rw [h0b] at hdet1;norm_num at hdet1
     have hc:c1=c2:=by
       have h1:b1*c1=-1:=by linear_combination -hdet1
       have h2:b1*c2=-1:=by linear_combination -hdet2
       exact mul_left_cancel₀ hb0 (h1.trans h2.symm)
     subst hc;rfl
   · intro bd hbd
     simp only [T0,mem_product,mem_filter,mem_univ,true_and,and_true] at hbd
     refine ⟨(0,bd.1,-bd.1⁻¹,bd.2),?_,rfl⟩
     simp only [SL2,mem_filter,mem_univ,true_and]
     refine ⟨?_,trivial⟩
     simp [mul_inv_cancel₀ hbd]
 have h1:((SL2 r).filter (fun g=>¬ g.1=0)).card=(r-1)*(r*r):=by
   let T1:Finset (ZMod r × ZMod r × ZMod r) :=((univ:Finset (ZMod r)).filter (fun a=>a≠0)) ×ˢ ((univ:Finset (ZMod r)) ×ˢ (univ:Finset (ZMod r)))
   have hT1:T1.card=(r-1)*(r*r):=by simp [T1,card_product,card_ne_zero_zmod,ZMod.card]
   rw [← hT1]
   refine card_bij (fun g _=>(g.1,g.2.1,g.2.2.1)) ?_ ?_ ?_
   · intro g hg
     simp only [SL2,mem_filter,mem_univ,true_and] at hg;simp [T1,hg.2]
   · intro g1 hg1 g2 hg2 heq
     simp only [SL2,mem_filter,mem_univ,true_and] at hg1 hg2;simp only [Prod.mk.injEq] at heq
     rcases g1 with ⟨a1,b1,c1,d1⟩
     rcases g2 with ⟨a2,b2,c2,d2⟩
     simp only at hg1 hg2 heq
     rcases hg1 with ⟨hdet1,ha1⟩
     rcases hg2 with ⟨hdet2,_⟩
     rcases heq with ⟨ha,hb,hc⟩
     subst ha hb hc
     have hd:d1=d2:=by
       have h1':a1*d1=1+b1*c1:=by linear_combination hdet1
       have h2':a1*d2=1+b1*c1:=by linear_combination hdet2
       exact mul_left_cancel₀ ha1 (h1'.trans h2'.symm)
     subst hd;rfl
   · intro abc habc
     simp only [T1,mem_product,mem_filter,mem_univ,true_and,and_true] at habc
     refine ⟨(abc.1,abc.2.1,abc.2.2,(1+abc.2.1*abc.2.2)*abc.1⁻¹),?_,rfl⟩
     simp only [SL2,mem_filter,mem_univ,true_and]
     refine ⟨?_,habc⟩
     have ha:abc.1*((1+abc.2.1*abc.2.2)*abc.1⁻¹)=1+abc.2.1*abc.2.2:=by rw [mul_comm abc.1,mul_assoc,inv_mul_cancel₀ habc,mul_one]
     rw [ha];ring
 rw [hsplit,h0,h1]
 have hr1:1≤r:=hr.one_le
 have hr2:1≤r^2:=by nlinarith [hr.two_le]
 zify [hr1,hr2]
 ring
private lemma disc_not_sq (p:ℕ) (hp300:300<p) (σ:ℤ) (hσ:σ=(p:ℤ)∨σ=-(p:ℤ)) : ∀ m:ℤ,m^2≠(p:ℤ)^2-4*σ:=by
 intro m hm
 have hpZ:(300:ℤ)<(p:ℤ):=by exact_mod_cast hp300
 have hsq:|m|^2=(p:ℤ)^2-4*σ:=by simpa [sq_abs] using hm
 rcases hσ with rfl | rfl
 · rcases le_or_gt |m| ((p:ℤ)-3) with h | h
   · have h0:0≤|m|:=abs_nonneg m
     nlinarith
   · have hge:(p:ℤ)-2≤|m|:=by omega
     nlinarith
 · rcases le_or_gt |m| ((p:ℤ)+1) with h | h
   · have h0:0≤|m|:=abs_nonneg m
     nlinarith
   · have hge:(p:ℤ)+2≤|m|:=by omega
     nlinarith
private lemma form_ne_zero_of_not_sq {w1 t w2 Δ:ℤ} (hw1:0<w1) (hdisc:t^2-4*w1*w2=Δ) (hnsq:∀ m:ℤ,m^2≠Δ) (u v:ℤ) (huv:u≠0∨v≠0) : w1*u^2+t*u*v+w2*v^2≠0:=by
 intro h0
 by_cases hv:v=0
 · subst hv
   have hu:u≠0:=huv.resolve_right (by simp)
   have hwu:w1*u^2=0:=by linear_combination h0
   have hu2:u*u=0:=by
     have:u^2=0:=(mul_eq_zero.mp hwu).resolve_left (ne_of_gt hw1)
     simpa [sq] using this
   exact hu (mul_self_eq_zero.mp hu2)
 · set k:ℤ:=2*w1*u+t*v
   have hsq:k^2=Δ*v^2:=by
     simp only [k];linear_combination 4*w1*h0+v^2*hdisc
   set g:ℕ:=Int.gcd k v with hg_def
   have hg0:g≠0:=by
     intro h;exact hv (Int.gcd_eq_zero_iff.mp h).2
   have hgZ:(g:ℤ)≠0:=Nat.cast_ne_zero.mpr hg0
   rcases Int.gcd_dvd_left (a:=k) (b:=v) with ⟨k',hk'⟩
   rcases Int.gcd_dvd_right (a:=k) (b:=v) with ⟨v',hv'⟩
   rw [← hg_def] at hk' hv'
   set cA:ℤ:=Int.gcdA k v
   set cB:ℤ:=Int.gcdB k v
   have hbez:(g:ℤ)=k*cA+v*cB:=Int.gcd_eq_gcd_ab k v
   have hbez1:(g:ℤ)*1=(g:ℤ)*(k'*cA+v'*cB):=by
     calc (g:ℤ)*1=(g:ℤ):=mul_one _
       _=k*cA+v*cB:=hbez
       _=(g:ℤ)*(k'*cA+v'*cB):=by rw [hk',hv'];ring
   have hcop_eq:k'*cA+v'*cB=1 :=(mul_left_cancel₀ hgZ hbez1).symm
   have hcop:IsCoprime v' k':=⟨cB,cA,by linarith⟩
   have hsq':k'^2=Δ*v'^2:=by
     have hg2:(g:ℤ)^2≠0:=pow_ne_zero 2 hgZ
     apply mul_left_cancel₀ hg2
     calc (g:ℤ)^2*k'^2=k^2:=by rw [hk'];ring
       _=Δ*v^2:=hsq
       _=(g:ℤ)^2*(Δ*v'^2):=by rw [hv'];ring
   have hdvd:v'∣k'^2:=⟨Δ*v',by linarith⟩
   have hcop2:IsCoprime v' (k'^2):=hcop.pow_right
   rcases hcop2 with ⟨x,y,hxy⟩
   rcases hdvd with ⟨z,hz⟩
   have hv1:v'*(x+y*z)=1:=by
     calc v'*(x+y*z)=x*v'+y*(v'*z):=by ring
       _=x*v'+y*k'^2:=by rw [← hz]
       _=1:=hxy
   have hvsq:v'^2=1:=by
     rcases Int.eq_one_or_neg_one_of_mul_eq_one hv1 with h | h <;> simp [h]
   rw [hvsq,mul_one] at hsq';exact hnsq k' hsq'
private lemma exists_reduced_equiv {w1 t w2 Δ:ℤ} (hw1:0<w1) (hΔ:0<Δ) (hdisc:t^2-4*w1*w2=Δ) (hnsq:∀ m:ℤ,m^2≠Δ) : ∃ A B C a0 b0 c0 d0:ℤ,(A,B,C)∈ReducedForms Δ∧|B|≤|A|∧|A|≤|C| ∧a0*d0-b0*c0=1 ∧w1=A*a0^2+B*a0*c0+C*c0^2 ∧w2=A*b0^2+B*b0*d0+C*d0^2 ∧t=2*A*a0*b0+B*(a0*d0+b0*c0)+2*C*c0*d0:=by
 classical
 let Q:ℤ→ℤ→ℤ:=fun u v=>w1*u^2+t*u*v+w2*v^2
 have hex:∃ m:ℕ,∃ u v:ℤ,(u≠0∨v≠0)∧(Q u v).natAbs=m :=⟨w1.natAbs,1,0,Or.inl one_ne_zero,by simp [Q]⟩
 set m0:ℕ:=Nat.find hex with hm0_def
 obtain ⟨u0,v0,huv0,hm0⟩:=Nat.find_spec hex
 rw [← hm0_def] at hm0
 have hmin:∀ u v:ℤ,(u≠0∨v≠0)→m0≤(Q u v).natAbs :=fun u v h=>Nat.find_min' hex ⟨u,v,h,rfl⟩
 have hQ0:Q u0 v0≠0:=form_ne_zero_of_not_sq hw1 hdisc hnsq u0 v0 huv0
 have hm0_pos:0< m0:=by
   rw [← hm0];exact Int.natAbs_pos.mpr hQ0
 have hgcd1:Int.gcd u0 v0=1:=by
   set g:ℕ:=Int.gcd u0 v0 with hg_def
   have hg0:g≠0:=by
     intro h
     rcases Int.gcd_eq_zero_iff.mp h with ⟨hu,hv⟩
     exact huv0.elim (fun h1=>h1 hu) (fun h2=>h2 hv)
   rcases Int.gcd_dvd_left (a:=u0) (b:=v0) with ⟨u',hu'⟩
   rcases Int.gcd_dvd_right (a:=u0) (b:=v0) with ⟨v',hv'⟩
   rw [← hg_def] at hu' hv'
   have huv':u'≠0∨v'≠0:=by
     by_contra h
     push Not at h
     rw [h.1,mul_zero] at hu';rw [h.2,mul_zero] at hv';exact huv0.elim (fun h1=>h1 hu') (fun h2=>h2 hv')
   have hQscale:Q u0 v0=(g:ℤ)^2*Q u' v':=by
     dsimp only [Q];rw [hu',hv'];ring
   have habs:m0=g^2*(Q u' v').natAbs:=by rw [← hm0,hQscale,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
   have hle:m0≤(Q u' v').natAbs:=hmin u' v' huv'
   have hmul:g^2*m0≤1*m0:=by
     calc g^2*m0≤g^2*(Q u' v').natAbs:=Nat.mul_le_mul_left _ hle
       _=m0:=habs.symm
       _=1*m0:=(one_mul m0).symm
   have hg2:g^2≤1:=Nat.le_of_mul_le_mul_right hmul hm0_pos
   have hg1:1≤g:=Nat.pos_of_ne_zero hg0
   nlinarith
 have hbez:(1:ℤ)=u0*Int.gcdA u0 v0+v0*Int.gcdB u0 v0:=by simpa [hgcd1] using Int.gcd_eq_gcd_ab u0 v0
 let s0:ℤ:=-Int.gcdB u0 v0
 let r0:ℤ:=Int.gcdA u0 v0
 have hdet0:u0*r0-s0*v0=1:=by
   simp only [s0,r0];linarith
 let A:ℤ:=Q u0 v0
 have hA0:A≠0:=hQ0
 let B0:ℤ:=2*w1*u0*s0+t*(u0*r0+s0*v0)+2*w2*v0*r0
 let d:ℤ:=2*|A|
 have hd_pos:0<d:=by
   have:0 < |A|:=abs_pos.mpr hA0
   linarith
 let qdiv:ℤ:=(B0+|A|)/d
 let k:ℤ:=if 0<A then -qdiv else qdiv
 have h2Ak:2*A*k=-(d*qdiv):=by
   by_cases hAp:0<A
   · simp only [k,hAp,↓reduceIte,d,abs_of_pos hAp]
     ring
   · have hAn:A<0:=lt_of_le_of_ne (le_of_not_gt hAp) hA0
     simp only [k,hAp,↓reduceIte,d,abs_of_neg hAn];ring
 let s:ℤ:=s0+k*u0
 let r:ℤ:=r0+k*v0
 have hdet:u0*r-s*v0=1:=by
   simp only [s,r];linear_combination hdet0
 let B:ℤ:=2*w1*u0*s+t*(u0*r+s*v0)+2*w2*v0*r
 let C:ℤ:=Q s r
 have hB_eq:B=B0+2*A*k:=by
   simp only [B,B0,A,Q,s,r];ring
 have hBA:|B|≤|A|:=by
   have hrem:(B0+|A|) % d+d*qdiv=B0+|A|:=Int.emod_add_mul_ediv (B0+|A|) d
   have hmod_nn:0≤(B0+|A|) % d:=Int.emod_nonneg _ (ne_of_gt hd_pos)
   have hmod_lt:(B0+|A|) % d<d:=Int.emod_lt_of_pos _ hd_pos
   have hBval:B=(B0+|A|) % d-|A|:=by
     rw [hB_eq,h2Ak];linarith
   rw [hBval,abs_le]
   constructor <;> linarith
 have hAC_le:|A|≤|C|:=by
   have hsr:s≠0∨r≠0:=by
     by_contra h
     push Not at h
     rw [h.1,h.2] at hdet;norm_num at hdet
   have hle:m0≤C.natAbs:=hmin s r hsr
   have hleZ:(m0:ℤ)≤(C.natAbs:ℤ):=by exact_mod_cast hle
   have hAabs:(m0:ℤ)=|A|:=by rw [← hm0,Int.natCast_natAbs]
   rw [hAabs,Int.natCast_natAbs] at hleZ;exact hleZ
 have hdiscABC:B^2-4*A*C=Δ:=by
   have hpol:B^2-4*A*C=(u0*r-s*v0)^2*(t^2-4*w1*w2):=by
     simp only [A,B,C,Q];ring
   rw [hpol,hdet,hdisc];ring
 have hAC_neg:A*C<0:=by
   by_contra h
   push Not at h
   have hB2:B^2≤A^2:=by
     rw [← sq_abs B,← sq_abs A];nlinarith [abs_nonneg B,abs_nonneg A]
   have hA2:A^2≤A*C:=by
     have habsAC:|A| *|C|=A*C:=by rw [← abs_mul,abs_of_nonneg h]
     rw [← sq_abs A,← habsAC];nlinarith [abs_nonneg A]
   linarith
 have h4AC:4*|A| *|C|≤Δ:=by
   have habsAC:|A| *|C|=-(A*C):=by rw [← abs_mul,abs_of_neg hAC_neg]
   have hB2nn:0≤B^2:=sq_nonneg B
   linarith
 have hA1:1≤|A|:=by
   have:0 < |A|:=abs_pos.mpr hA0
   omega
 have hC1:1≤|C|:=le_trans hA1 hAC_le
 have hCΔ:|C|≤Δ:=by nlinarith
 have hAΔ:|A|≤Δ:=le_trans hAC_le hCΔ
 have hBΔ:|B|≤Δ:=le_trans hBA hAΔ
 have hred:(A,B,C)∈ReducedForms Δ:=by
   simp only [ReducedForms,mem_filter,mem_product,mem_Icc]
   refine ⟨⟨abs_le.mp hAΔ,abs_le.mp hBΔ,abs_le.mp hCΔ⟩,hA0,hdiscABC⟩
 refine ⟨A,B,C,r,-s,-v0,u0,hred,hBA,hAC_le,?_,?_,?_,?_⟩
 · linear_combination hdet
 · have hpol:A*r^2+B*r*(-v0)+C*(-v0)^2=(u0*r-s*v0)^2*w1:=by
     simp only [A,B,C,Q];ring
   rw [hpol,hdet];ring
 · have hpol:A*(-s)^2+B*(-s)*u0+C*u0^2=(u0*r-s*v0)^2*w2:=by
     simp only [A,B,C,Q];ring
   rw [hpol,hdet];ring
 · have hpol:2*A*r*(-s)+B*(r*u0+(-s)*(-v0))+2*C*(-v0)*u0 =(u0*r-s*v0)^2*t:=by
     simp only [A,B,C,Q];ring
   rw [hpol,hdet];ring
private def matMul (M N:ℤ × ℤ × ℤ × ℤ):ℤ × ℤ × ℤ × ℤ :=(M.1*N.1+M.2.1*N.2.2.1,M.1*N.2.1+M.2.1*N.2.2.2,M.2.2.1*N.1+M.2.2.2*N.2.2.1,M.2.2.1*N.2.1+M.2.2.2*N.2.2.2)
private def matInv (M:ℤ × ℤ × ℤ × ℤ):ℤ × ℤ × ℤ × ℤ :=(M.2.2.2,-M.2.1,-M.2.2.1,M.1)
private def matPowNat (M:ℤ × ℤ × ℤ × ℤ):ℕ→ℤ × ℤ × ℤ × ℤ
 | 0=>(1,0,0,1)
 | n+1=>matMul M (matPowNat M n)
private def matPow (M:ℤ × ℤ × ℤ × ℤ):ℤ→ℤ × ℤ × ℤ × ℤ
 | Int.ofNat n=>matPowNat M n
 | Int.negSucc n=>matPowNat (matInv M) (n+1)
private lemma matMul_det (M N:ℤ × ℤ × ℤ × ℤ) : (matMul M N).1*(matMul M N).2.2.2-(matMul M N).2.1*(matMul M N).2.2.1 =(M.1*M.2.2.2-M.2.1*M.2.2.1)*(N.1*N.2.2.2-N.2.1*N.2.2.1):=by
 simp only [matMul];ring
private lemma matInv_det (M:ℤ × ℤ × ℤ × ℤ) : (matInv M).1*(matInv M).2.2.2-(matInv M).2.1*(matInv M).2.2.1 =M.1*M.2.2.2-M.2.1*M.2.2.1:=by
 simp only [matInv];ring
private lemma matMul_form_action (A B C:ℤ) (M N:ℤ × ℤ × ℤ × ℤ) (hA:A*M.1^2+B*M.1*M.2.2.1+C*M.2.2.1^2=A) (hC:A*M.2.1^2+B*M.2.1*M.2.2.2+C*M.2.2.2^2=C) (hB:2*A*M.1*M.2.1+B*(M.1*M.2.2.2+M.2.1*M.2.2.1) +2*C*M.2.2.1*M.2.2.2=B) :
   let P:=matMul M N
   A*P.1^2+B*P.1*P.2.2.1+C*P.2.2.1^2 =A*N.1^2+B*N.1*N.2.2.1+C*N.2.2.1^2 ∧
   A*P.2.1^2+B*P.2.1*P.2.2.2+C*P.2.2.2^2 =A*N.2.1^2+B*N.2.1*N.2.2.2+C*N.2.2.2^2 ∧
   2*A*P.1*P.2.1+B*(P.1*P.2.2.2+P.2.1*P.2.2.1) +2*C*P.2.2.1*P.2.2.2 =2*A*N.1*N.2.1+B*(N.1*N.2.2.2+N.2.1*N.2.2.1) +2*C*N.2.2.1*N.2.2.2:=by
 refine ⟨?_,?_,?_⟩
 · simp only [matMul]
   linear_combination N.1^2*hA+N.1*N.2.2.1*hB+N.2.2.1^2*hC
 · simp only [matMul]
   linear_combination N.2.1^2*hA+N.2.1*N.2.2.2*hB+N.2.2.2^2*hC
 · simp only [matMul]
   linear_combination 2*N.1*N.2.1*hA+(N.1*N.2.2.2+N.2.1*N.2.2.1)*hB +2*N.2.2.1*N.2.2.2*hC
private lemma matPowNat_props (A B C:ℤ) (s ε:ℝ) (M N:ℤ × ℤ × ℤ × ℤ) (hMdet:M.1*M.2.2.2-M.2.1*M.2.2.1=1) (hMA:A*M.1^2+B*M.1*M.2.2.1+C*M.2.2.1^2=A) (hMC:A*M.2.1^2+B*M.2.1*M.2.2.2+C*M.2.2.2^2=C) (hMB:2*A*M.1*M.2.1+B*(M.1*M.2.2.2+M.2.1*M.2.2.1) +2*C*M.2.2.1*M.2.2.2=B) (hMeig:∀ x y:ℤ,2*(A:ℝ)*((M.1*x+M.2.1*y:ℤ):ℝ) +((B:ℝ)+s)*((M.2.2.1*x+M.2.2.2*y:ℤ):ℝ) =ε*(2*(A:ℝ)*(x:ℝ)+((B:ℝ)+s)*(y:ℝ))) (n:ℕ) :
   let P:=matMul (matPowNat M n) N
   P.1*P.2.2.2-P.2.1*P.2.2.1=N.1*N.2.2.2-N.2.1*N.2.2.1 ∧
   A*P.1^2+B*P.1*P.2.2.1+C*P.2.2.1^2 =A*N.1^2+B*N.1*N.2.2.1+C*N.2.2.1^2 ∧
   A*P.2.1^2+B*P.2.1*P.2.2.2+C*P.2.2.2^2 =A*N.2.1^2+B*N.2.1*N.2.2.2+C*N.2.2.2^2 ∧
   2*A*P.1*P.2.1+B*(P.1*P.2.2.2+P.2.1*P.2.2.1) +2*C*P.2.2.1*P.2.2.2 =2*A*N.1*N.2.1+B*(N.1*N.2.2.2+N.2.1*N.2.2.1) +2*C*N.2.2.1*N.2.2.2 ∧
   2*(A:ℝ)*(P.1:ℝ)+((B:ℝ)+s)*(P.2.2.1:ℝ) =ε^n*(2*(A:ℝ)*(N.1:ℝ)+((B:ℝ)+s)*(N.2.2.1:ℝ)):=by
 induction n with
 | zero =>
   simp [matPowNat,matMul]
 | succ n ih =>
   have hassoc:matMul (matPowNat M (n+1)) N=matMul M (matMul (matPowNat M n) N):=by
     simp only [matPowNat,matMul]
     refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
   rcases ih with ⟨ihdet,ih1,ih2,ih3,iheig⟩
   set Q:=matMul (matPowNat M n) N
   rw [hassoc]
   have hact:=matMul_form_action A B C M Q hMA hMC hMB
   refine ⟨?_,hact.1.trans ih1,hact.2.1.trans ih2,hact.2.2.trans ih3,?_⟩
   · rw [matMul_det,hMdet,one_mul,ihdet]
   · simp only [matMul]
     rw [hMeig Q.1 Q.2.2.1,iheig,pow_succ'];ring
private lemma pell_automorphism {A B C Δ uP:ℤ} (hΔ_pos:0<Δ) (hdiscABC:B^2-4*A*C=Δ) (huP_eq:uP^2 - Δ=4) (huP_gt:2<uP) :
   let s:ℝ:=Real.sqrt (Δ:ℝ)
   let ε:ℝ:=((uP:ℝ)+s)/2
   ∃ M:ℤ × ℤ × ℤ × ℤ,1<ε ∧M.1*M.2.2.2-M.2.1*M.2.2.1=1 ∧A*M.1^2+B*M.1*M.2.2.1+C*M.2.2.1^2=A ∧A*M.2.1^2+B*M.2.1*M.2.2.2+C*M.2.2.2^2=C ∧2*A*M.1*M.2.1+B*(M.1*M.2.2.2+M.2.1*M.2.2.1) +2*C*M.2.2.1*M.2.2.2=B ∧(matInv M).1*(matInv M).2.2.2-(matInv M).2.1*(matInv M).2.2.1=1 ∧A*(matInv M).1^2+B*(matInv M).1*(matInv M).2.2.1 +C*(matInv M).2.2.1^2=A ∧A*(matInv M).2.1^2+B*(matInv M).2.1*(matInv M).2.2.2 +C*(matInv M).2.2.2^2=C ∧2*A*(matInv M).1*(matInv M).2.1 +B*((matInv M).1*(matInv M).2.2.2+(matInv M).2.1*(matInv M).2.2.1) +2*C*(matInv M).2.2.1*(matInv M).2.2.2=B ∧(∀ x y:ℤ,2*(A:ℝ)*((M.1*x+M.2.1*y:ℤ):ℝ) +((B:ℝ)+s)*((M.2.2.1*x+M.2.2.2*y:ℤ):ℝ) =ε*(2*(A:ℝ)*(x:ℝ)+((B:ℝ)+s)*(y:ℝ))) ∧(∀ x y:ℤ,2*(A:ℝ)*(((matInv M).1*x+(matInv M).2.1*y:ℤ):ℝ) +((B:ℝ)+s)*(((matInv M).2.2.1*x+(matInv M).2.2.2*y:ℤ):ℝ) =ε⁻¹*(2*(A:ℝ)*(x:ℝ)+((B:ℝ)+s)*(y:ℝ))):=by
 intro s ε
 have heven:∃ m11:ℤ,2*m11=uP-B:=by
   rcases Int.even_or_odd (uP-B) with ⟨m,hm⟩ | ⟨m,hm⟩
   · exact ⟨m,by linarith⟩
   · exfalso
     have hprod:(uP-B)*(uP+B)=4*(1-A*C):=by linear_combination huP_eq-hdiscABC
     have hodd2:uP+B=2*(m+B)+1:=by linarith
     have hpar:2*(2*m*(m+B)+m+(m+B))+1=2*(2*(1-A*C)):=by
       rw [hm,hodd2] at hprod;linarith
     omega
 obtain ⟨m11,hm11⟩:=heven
 let m22:ℤ:=m11+B
 have hm22:2*m22=uP+B:=by simp only [m22];linarith
 let M:ℤ × ℤ × ℤ × ℤ:=(m11,-C,A,m22)
 have hΔR_pos:(0:ℝ)<(Δ:ℝ):=by exact_mod_cast hΔ_pos
 have hs_sq:s^2=(Δ:ℝ):=sq_sqrt (le_of_lt hΔR_pos)
 have hs_pos:0< s:=sqrt_pos.mpr hΔR_pos
 have hε_gt1:1<ε:=by
   have huPR:(2:ℝ)<(uP:ℝ):=by exact_mod_cast huP_gt
   simp only [ε];linarith
 have hε_inv:((uP:ℝ)-s)/2=ε⁻¹:=by
   have hprod:ε*(((uP:ℝ)-s)/2)=1:=by
     have huPR:(uP:ℝ)^2-(Δ:ℝ)=4:=by exact_mod_cast huP_eq
     simp only [ε]
     calc (((uP:ℝ)+s)/2)*(((uP:ℝ)-s)/2)
         = ((uP:ℝ)^2-s^2)/4:=by ring
       _=((uP:ℝ)^2-(Δ:ℝ))/4:=by rw [hs_sq]
       _=1:=by rw [huPR];norm_num
   exact eq_inv_of_mul_eq_one_right hprod
 have hMdet:M.1*M.2.2.2-M.2.1*M.2.2.1=1:=by
   simp only [M]
   have h4:4*(m11*m22-(-C)*A)=4:=by
     calc 4*(m11*m22-(-C)*A)
         = (2*m11)*(2*m22)+4*A*C:=by ring
       _=(uP-B)*(uP+B)+4*A*C:=by rw [hm11,hm22]
       _=(uP^2 - Δ)-(B^2-4*A*C - Δ):=by ring
       _=4:=by rw [huP_eq,hdiscABC];ring
   omega
 refine ⟨M,hε_gt1,hMdet,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · simp only [M]
   have h4:4*(A*m11^2+B*m11*A+C*A^2)=4*A:=by
     calc 4*(A*m11^2+B*m11*A+C*A^2)
         = A*((2*m11)^2+2*B*(2*m11)+4*A*C):=by ring
       _=A*((uP-B)^2+2*B*(uP-B)+(B^2 - Δ)):=by rw [hm11];linear_combination -A*hdiscABC
       _=A*(uP^2 - Δ):=by ring
       _=4*A:=by rw [huP_eq];ring
   omega
 · simp only [M]
   have h4:4*(A*(-C)^2+B*(-C)*m22+C*m22^2)=4*C:=by
     calc 4*(A*(-C)^2+B*(-C)*m22+C*m22^2)
         = C*(4*A*C-2*B*(2*m22)+(2*m22)^2):=by ring
       _=C*((B^2 - Δ)-2*B*(uP+B)+(uP+B)^2):=by rw [hm22];linear_combination -C*hdiscABC
       _=C*(uP^2 - Δ):=by ring
       _=4*C:=by rw [huP_eq];ring
   omega
 · simp only [M]
   have h4:4*(2*A*m11*(-C)+B*(m11*m22+(-C)*A)+2*C*A*m22)=4*B:=by
     calc 4*(2*A*m11*(-C)+B*(m11*m22+(-C)*A)+2*C*A*m22)
         = 4*A*C*(2*m22-2*m11)+B*((2*m11)*(2*m22)-4*A*C):=by ring
       _=4*A*C*((uP+B)-(uP-B))+B*((uP-B)*(uP+B)-4*A*C):=by rw [hm11,hm22]
       _=B*(uP^2-(B^2-4*A*C)):=by ring
       _=B*(uP^2 - Δ):=by rw [hdiscABC]
       _=4*B:=by rw [huP_eq];ring
   omega
 · rw [matInv_det,hMdet]
 · simp only [matInv,M]
   have h4:4*(A*m22^2+B*m22*(-A)+C*(-A)^2)=4*A:=by
     calc 4*(A*m22^2+B*m22*(-A)+C*(-A)^2)
         = A*((2*m22)^2-2*B*(2*m22)+4*A*C):=by ring
       _=A*((uP+B)^2-2*B*(uP+B)+(B^2 - Δ)):=by rw [hm22];linear_combination -A*hdiscABC
       _=A*(uP^2 - Δ):=by ring
       _=4*A:=by rw [huP_eq];ring
   omega
 · simp only [matInv,M]
   have h4:4*(A*(- -C)^2+B*(- -C)*m11+C*m11^2)=4*C:=by
     calc 4*(A*(- -C)^2+B*(- -C)*m11+C*m11^2)
         = C*(4*A*C+2*B*(2*m11)+(2*m11)^2):=by ring
       _=C*((B^2 - Δ)+2*B*(uP-B)+(uP-B)^2):=by rw [hm11];linear_combination -C*hdiscABC
       _=C*(uP^2 - Δ):=by ring
       _=4*C:=by rw [huP_eq];ring
   omega
 · simp only [matInv,M]
   have h4:4*(2*A*m22*(- -C)+B*(m22*m11+(- -C)*(-A)) +2*C*(-A)*m11)=4*B:=by
     calc 4*(2*A*m22*(- -C)+B*(m22*m11+(- -C)*(-A)) +
             2*C*(-A)*m11)
         = 4*A*C*(2*m22-2*m11)+B*((2*m11)*(2*m22)-4*A*C):=by ring
       _=4*A*C*((uP+B)-(uP-B))+B*((uP-B)*(uP+B)-4*A*C):=by rw [hm11,hm22]
       _=B*(uP^2-(B^2-4*A*C)):=by ring
       _=B*(uP^2 - Δ):=by rw [hdiscABC]
       _=4*B:=by rw [huP_eq];ring
   omega
 · intro x y
   have hm11R:2*(m11:ℝ)=(uP:ℝ)-(B:ℝ):=by exact_mod_cast hm11
   have hm22R:2*(m22:ℝ)=(uP:ℝ)+(B:ℝ):=by exact_mod_cast hm22
   have hdiscR:(B:ℝ)^2-4*(A:ℝ)*(C:ℝ)=(Δ:ℝ):=by exact_mod_cast hdiscABC
   simp only [M,ε];push_cast;linear_combination (A:ℝ)*(x:ℝ)*hm11R +((B:ℝ)+s)*(y:ℝ)/2*hm22R +(y:ℝ)/2*hdiscR-(y:ℝ)/2*hs_sq
 · intro x y
   have hm11R:2*(m11:ℝ)=(uP:ℝ)-(B:ℝ):=by exact_mod_cast hm11
   have hm22R:2*(m22:ℝ)=(uP:ℝ)+(B:ℝ):=by exact_mod_cast hm22
   have hdiscR:(B:ℝ)^2-4*(A:ℝ)*(C:ℝ)=(Δ:ℝ):=by exact_mod_cast hdiscABC
   rw [← hε_inv];simp only [matInv,M];push_cast;linear_combination (A:ℝ)*(x:ℝ)*hm22R +((B:ℝ)+s)*(y:ℝ)/2*hm11R - (y:ℝ)/2*hdiscR+(y:ℝ)/2*hs_sq
private lemma recover_coord_bounds {p X:ℕ} {A B:ℤ} {s ε sqA sqX:ℝ} (hA0:A≠0) (hBA:|B|≤|A|) (hs_ge1:1≤ s) (hε_gt1:1<ε) (hε_lt:ε<(p:ℝ)+2) (hsqA_pos:0< sqA) (hsqX_pos:0< sqX) (hsqA_le:sqA≤(p:ℝ)^2+4*(p:ℝ)) (hsqX_le:sqX≤(Nat.sqrt X:ℝ)+1) {x y:ℤ} (hLp:|2*(A:ℝ)*(x:ℝ)+((B:ℝ)+s)*(y:ℝ)|≤5*ε*sqA*sqX) (hLm:|2*(A:ℝ)*(x:ℝ)+((B:ℝ)-s)*(y:ℝ)|≤5*sqA*sqX) :
   |x|≤((10*(p+2)*(p^2+4*p):ℕ):ℤ)*((Nat.sqrt X:ℤ)+1) ∧
   |y|≤((10*(p+2)*(p^2+4*p):ℕ):ℤ)*((Nat.sqrt X:ℤ)+1):=by
 have hAR_ne:(A:ℝ)≠0:=Int.cast_ne_zero.mpr hA0
 have hA1R:(1:ℝ)≤|(A:ℝ)|:=by
   have:(1:ℤ)≤|A|:=by have:=abs_pos.mpr hA0;omega
   exact_mod_cast this
 set L1:=2*(A:ℝ)*(x:ℝ)+((B:ℝ)+s)*(y:ℝ)
 set L2:=2*(A:ℝ)*(x:ℝ)+((B:ℝ)-s)*(y:ℝ)
 have hLsum:|L1|+|L2|≤10*ε*sqA*sqX:=by
   have:5*sqA*sqX≤5*ε*sqA*sqX:=by nlinarith [mul_pos hsqA_pos hsqX_pos]
   linarith
 have hyR:|(y:ℝ)|≤5*ε*sqA*sqX:=by
   have h2sy:2*s*(y:ℝ)=L1-L2:=by simp only [L1,L2];ring
   have h1:2*s*|(y:ℝ)|≤|L1|+|L2|:=by
     calc 2*s*|(y:ℝ)|=|2*s*(y:ℝ)|:=by
           rw [abs_mul,abs_of_pos (show (0:ℝ)<2*s by linarith)]
       _=|L1-L2|:=by rw [h2sy]
       _≤|L1|+|L2|:=abs_sub L1 L2
   have h2:2*|(y:ℝ)|≤2*s*|(y:ℝ)|:=by nlinarith [abs_nonneg (y:ℝ)]
   linarith
 have hxR:|(x:ℝ)|≤5*ε*sqA*sqX:=by
   have h4Ax:4*(A:ℝ)*(x:ℝ)=(L1+L2)-2*(B:ℝ)*(y:ℝ):=by simp only [L1,L2];ring
   have hBAR:|(B:ℝ)|≤|(A:ℝ)|:=by exact_mod_cast hBA
   have h1:4*|(A:ℝ)| *|(x:ℝ)|≤|L1|+|L2|+2*|(A:ℝ)| *|(y:ℝ)|:=by
     calc 4*|(A:ℝ)| *|(x:ℝ)|=|4*(A:ℝ)*(x:ℝ)|:=by
           rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4)]
       _=|(L1+L2)-2*(B:ℝ)*(y:ℝ)|:=by rw [h4Ax]
       _≤|L1+L2|+|2*(B:ℝ)*(y:ℝ)|:=abs_sub _ _
       _≤(|L1|+|L2|)+2*|(B:ℝ)| *|(y:ℝ)|:=by
           have h2B:|2*(B:ℝ)*(y:ℝ)|=2*|(B:ℝ)| *|(y:ℝ)|:=by rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
           linarith [abs_add_le L1 L2]
       _≤|L1|+|L2|+2*|(A:ℝ)| *|(y:ℝ)|:=by nlinarith [abs_nonneg (y:ℝ)]
   have h2:4*|(A:ℝ)| *|(x:ℝ)|≤4*|(A:ℝ)| *(5*ε*sqA*sqX):=by
     have hsqA_le':10*ε*sqA*sqX≤10*|(A:ℝ)| *ε*sqA*sqX:=by
       have:0≤10*ε*sqA*sqX:=by positivity
       nlinarith
     nlinarith [abs_pos.mpr hAR_ne]
   exact le_of_mul_le_mul_left h2 (by positivity)
 have hmain:5*ε*sqA*sqX ≤ ((10*(p+2)*(p^2+4*p):ℕ):ℝ)*((Nat.sqrt X:ℝ)+1):=by
   have h1:5*ε*sqA*sqX≤5*((p:ℝ)+2)*((p:ℝ)^2+4*(p:ℝ)) *((Nat.sqrt X:ℝ)+1):=by
     have hb:5*ε*sqA≤5*((p:ℝ)+2)*((p:ℝ)^2+4*(p:ℝ)):=by
       have h5ε:5*ε≤5*((p:ℝ)+2):=by linarith
       exact mul_le_mul h5ε hsqA_le (le_of_lt hsqA_pos) (by positivity)
     exact mul_le_mul hb hsqX_le (le_of_lt hsqX_pos) (by positivity)
   push_cast
   nlinarith [show (0:ℝ)≤((p:ℝ)+2)*((p:ℝ)^2+4*(p:ℝ)) *((Nat.sqrt X:ℝ)+1) by positivity]
 constructor
 · have hR:((|x|:ℤ):ℝ) ≤ ((((10*(p+2)*(p^2+4*p):ℕ):ℤ)*((Nat.sqrt X:ℤ)+1):ℤ):ℝ):=by
     push_cast
     have hx':|(x:ℝ)|≤((10*(p+2)*(p^2+4*p):ℕ):ℝ) *((Nat.sqrt X:ℝ)+1):=le_trans hxR hmain
     simpa using hx'
   exact_mod_cast hR
 · have hR:((|y|:ℤ):ℝ) ≤ ((((10*(p+2)*(p^2+4*p):ℕ):ℤ)*((Nat.sqrt X:ℤ)+1):ℤ):ℝ):=by
     push_cast
     have hy':|(y:ℝ)|≤((10*(p+2)*(p^2+4*p):ℕ):ℝ) *((Nat.sqrt X:ℝ)+1):=le_trans hyR hmain
     simpa using hy'
   exact_mod_cast hR
theorem bqf_box_reduction (p:ℕ) (hp:p.Prime) (hp300:300<p) (σ:ℤ) (hσ:σ=(p:ℤ)∨σ=-(p:ℤ)) : ∃ K:ℕ,0<K∧∀ X:ℕ,10*p^2≤X→∀ q w1 w2:ℕ,X≤q→q<2*X→X<w1→w1<w2→w2<4*X → (q:ℤ)^2-(p:ℤ)*q+σ=(w1:ℤ)*w2 → ∃ f∈ReducedForms ((p:ℤ)^2-4*σ),∃ a b c d:ℤ,a*d-b*c=1 ∧
       |a|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
       |b|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
       |c|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
       |d|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
       (w1:ℤ)=f.1*a^2+f.2.1*a*c+f.2.2*c^2 ∧
       (w2:ℤ)=f.1*b^2+f.2.1*b*d+f.2.2*d^2 ∧
       2*(q:ℤ)-(p:ℤ) =2*f.1*a*b+f.2.1*(a*d+b*c)+2*f.2.2*c*d:=by
 let _:=hp
 refine ⟨10*(p+2)*(p^2+4*p),by positivity,?_⟩
 intro X hX q w1 w2 hXq hq2X hXw1 hw12 hw24 hrel
 have hpZ:(300:ℤ)<(p:ℤ):=by exact_mod_cast hp300
 let Δ:ℤ:=(p:ℤ)^2-4*σ
 have hΔ_pos:0<Δ:=by rcases hσ with rfl | rfl <;> nlinarith
 have hΔ_ge1:(1:ℤ)≤Δ:=by omega
 have hΔ_le:Δ≤(p:ℤ)^2+4*(p:ℤ):=by rcases hσ with rfl | rfl <;> nlinarith
 let t:ℤ:=2*(q:ℤ)-(p:ℤ)
 have hdisc:t^2-4*(w1:ℤ)*(w2:ℤ)=Δ:=by
   simp only [t,Δ];linear_combination 4*hrel
 have hw1_pos:(0:ℤ)<(w1:ℤ):=by
   have:0<w1:=by nlinarith
   exact_mod_cast this
 obtain ⟨A,B,C,a0,b0,c0,d0,hred,hBA,_,hdet0,hw1_eq,hw2_eq,ht_eq⟩ :=exists_reduced_equiv hw1_pos hΔ_pos hdisc (disc_not_sq p hp300 σ hσ)
 have hred_mem:=hred
 simp only [ReducedForms,mem_filter,mem_product,mem_Icc] at hred_mem
 have hA0:A≠0:=hred_mem.2.1
 have hdiscABC:B^2-4*A*C=Δ:=hred_mem.2.2
 have hA_le_Δ:|A|≤Δ:=abs_le.mpr hred_mem.1.1
 let uP:ℤ:=if σ=(p:ℤ) then (p:ℤ)-2 else (p:ℤ)+2
 have huP_eq:uP^2 - Δ=4:=by
   rcases hσ with rfl | rfl
   · simp only [uP,Δ,↓reduceIte];ring
   · have hne:-(p:ℤ)≠(p:ℤ):=by omega
     simp only [uP,Δ,hne,↓reduceIte];ring
 have huP_gt:2<uP:=by
   rcases hσ with rfl | rfl
   · simp only [uP,↓reduceIte];omega
   · have hne:-(p:ℤ)≠(p:ℤ):=by omega
     simp only [uP,hne,↓reduceIte];omega
 have huP_hi:uP≤(p:ℤ)+2:=by
   rcases hσ with rfl | rfl
   · simp only [uP,↓reduceIte];omega
   · have hne:-(p:ℤ)≠(p:ℤ):=by omega
     simp only [uP,hne,↓reduceIte];omega
 obtain ⟨M,hε_gt1,hMdet,hMA,hMC,hMB,hMi_det,hMiA,hMiC,hMiB,hMeig,hMieig⟩ :=pell_automorphism hΔ_pos hdiscABC huP_eq huP_gt
 let s:ℝ:=Real.sqrt (Δ:ℝ)
 let ε:ℝ:=((uP:ℝ)+s)/2
 have hΔR_pos:(0:ℝ)<(Δ:ℝ):=by exact_mod_cast hΔ_pos
 have hs_sq:s^2=(Δ:ℝ):=sq_sqrt (le_of_lt hΔR_pos)
 have hs_pos:0< s:=sqrt_pos.mpr hΔR_pos
 have hs_ge1:(1:ℝ)≤ s:=by
   have:(1:ℝ)≤(Δ:ℝ):=by exact_mod_cast hΔ_ge1
   calc (1:ℝ)=Real.sqrt 1:=Real.sqrt_one.symm
     _≤Real.sqrt (Δ:ℝ):=sqrt_le_sqrt this
 have hε_gt1':1<ε:=hε_gt1
 have hε_pos:0<ε:=by linarith only [hε_gt1']
 have hε_lt:ε<(p:ℝ)+2:=by
   have hs_lt:s<(p:ℝ)+2:=by
     have hΔlt:(Δ:ℝ)<((p:ℝ)+2)^2:=by
       have hsqp:((p:ℤ)+2)^2=(p:ℤ)^2+4*(p:ℤ)+4:=by ring
       have:Δ<((p:ℤ)+2)^2:=by linarith only [hΔ_le,hsqp]
       exact_mod_cast this
     calc s=Real.sqrt (Δ:ℝ):=rfl
       _<Real.sqrt (((p:ℝ)+2)^2):=Real.sqrt_lt_sqrt (le_of_lt hΔR_pos) hΔlt
       _=(p:ℝ)+2:=Real.sqrt_sq (by positivity)
   have huPR:(uP:ℝ)≤(p:ℝ)+2:=by exact_mod_cast huP_hi
   simp only [ε];linarith only [hs_lt,huPR]
 let N0:ℤ × ℤ × ℤ × ℤ:=(a0,b0,c0,d0)
 let Lp0:ℝ:=2*(A:ℝ)*(a0:ℝ)+((B:ℝ)+s)*(c0:ℝ)
 let Lm0:ℝ:=2*(A:ℝ)*(a0:ℝ)+((B:ℝ)-s)*(c0:ℝ)
 have hAR_ne:(A:ℝ)≠0:=Int.cast_ne_zero.mpr hA0
 have hw1R_pos:(0:ℝ)<(w1:ℝ):=by exact_mod_cast hw1_pos
 have hLp0_ne:Lp0≠0:=by
   have hLpLm0:Lp0*Lm0=4*(A:ℝ)*(w1:ℝ):=by
     have hw1R:(w1:ℝ)=(A:ℝ)*(a0:ℝ)^2+(B:ℝ)*(a0:ℝ)*(c0:ℝ) +(C:ℝ)*(c0:ℝ)^2:=by exact_mod_cast hw1_eq
     have hdiscR:(B:ℝ)^2-4*(A:ℝ)*(C:ℝ)=(Δ:ℝ):=by exact_mod_cast hdiscABC
     simp only [Lp0,Lm0];linear_combination -4*(A:ℝ)*hw1R+(c0:ℝ)^2*hdiscR-(c0:ℝ)^2*hs_sq
   intro h0;rw [h0,zero_mul] at hLpLm0
   exact (mul_ne_zero (mul_ne_zero (by norm_num) hAR_ne) (ne_of_gt hw1R_pos)) hLpLm0.symm
 let R:ℝ:=Real.sqrt (4*|(A:ℝ)| *(w1:ℝ))
 have hR_pos:0<R:=sqrt_pos.mpr (by positivity)
 have hR_sq:R^2=4*|(A:ℝ)| *(w1:ℝ):=sq_sqrt (by positivity)
 have hlogε_pos:0<log ε:=log_pos hε_gt1
 let k:ℤ:=⌈log (R/|Lp0|)/log ε⌉
 have hεk_lo:R/|Lp0|≤ε^k:=by
   have hk_lo:log (R/|Lp0|)≤(k:ℝ)*log ε :=(div_le_iff₀ hlogε_pos).mp (Int.le_ceil _)
   have hexp_eq:Real.exp ((k:ℝ)*log ε)=ε^k:=by rw [mul_comm,← Real.rpow_def_of_pos hε_pos,Real.rpow_intCast]
   rw [← hexp_eq]
   calc R/|Lp0|=Real.exp (log (R/|Lp0|)):=(exp_log (by positivity)).symm
     _≤Real.exp ((k:ℝ)*log ε):=exp_le_exp.mpr hk_lo
 have hεk_hi:ε^k<ε*(R/|Lp0|):=by
   have hk_hi:(k:ℝ)*log ε<log (R/|Lp0|)+log ε:=by
     have h1:(k:ℝ)<log (R/|Lp0|)/log ε+1:=Int.ceil_lt_add_one _
     have h2:=mul_lt_mul_of_pos_right h1 hlogε_pos
     rw [add_mul,one_mul,div_mul_cancel₀ _ (ne_of_gt hlogε_pos)] at h2;exact h2
   have hexp_eq:Real.exp ((k:ℝ)*log ε)=ε^k:=by rw [mul_comm,← Real.rpow_def_of_pos hε_pos,Real.rpow_intCast]
   rw [← hexp_eq]
   calc Real.exp ((k:ℝ)*log ε)
       < Real.exp (log (R/|Lp0|)+log ε):=Real.exp_lt_exp.mpr hk_hi
     _=Real.exp (log (R/|Lp0|))*Real.exp (log ε):=exp_add _ _
     _=(R/|Lp0|)*ε:=by rw [exp_log (by positivity),exp_log hε_pos]
     _=ε*(R/|Lp0|):=mul_comm _ _
 have hPprops_all:∀ k':ℤ,
     let P:=matMul (matPow M k') N0
     P.1*P.2.2.2-P.2.1*P.2.2.1=1 ∧
     (w1:ℤ)=A*P.1^2+B*P.1*P.2.2.1+C*P.2.2.1^2 ∧
     (w2:ℤ)=A*P.2.1^2+B*P.2.1*P.2.2.2+C*P.2.2.2^2 ∧
     t=2*A*P.1*P.2.1+B*(P.1*P.2.2.2+P.2.1*P.2.2.1) +2*C*P.2.2.1*P.2.2.2 ∧
     2*(A:ℝ)*(P.1:ℝ)+((B:ℝ)+s)*(P.2.2.1:ℝ)=ε^k'*Lp0:=by
   intro k'
   cases k' with
   | ofNat n =>
     have hp':=matPowNat_props A B C s ε M N0 hMdet hMA hMC hMB hMeig n
     refine ⟨hp'.1.trans hdet0,hw1_eq.trans hp'.2.1.symm,hw2_eq.trans hp'.2.2.1.symm,ht_eq.trans hp'.2.2.2.1.symm,?_⟩
     simpa [matPow,N0,Lp0] using hp'.2.2.2.2
   | negSucc n =>
     have hp':=matPowNat_props A B C s ε⁻¹ (matInv M) N0 hMi_det hMiA hMiC hMiB hMieig (n+1)
     refine ⟨hp'.1.trans hdet0,hw1_eq.trans hp'.2.1.symm,hw2_eq.trans hp'.2.2.1.symm,ht_eq.trans hp'.2.2.2.1.symm,?_⟩
     simpa [matPow,N0,Lp0,zpow_negSucc,inv_pow] using hp'.2.2.2.2
 let P:=matMul (matPow M k) N0
 have hPprops:=hPprops_all k
 rcases hPprops with ⟨hPdet,hPw1,hPw2,hPt,hPLp⟩
 set a:=P.1
 set b:=P.2.1
 set c:=P.2.2.1
 set d:=P.2.2.2
 let Lp_ac:ℝ:=2*(A:ℝ)*(a:ℝ)+((B:ℝ)+s)*(c:ℝ)
 let Lm_ac:ℝ:=2*(A:ℝ)*(a:ℝ)+((B:ℝ)-s)*(c:ℝ)
 let Lp_bd:ℝ:=2*(A:ℝ)*(b:ℝ)+((B:ℝ)+s)*(d:ℝ)
 let Lm_bd:ℝ:=2*(A:ℝ)*(b:ℝ)+((B:ℝ)-s)*(d:ℝ)
 have hLp_lo:R≤|Lp_ac|:=by
   rw [show Lp_ac=ε^k*Lp0 from hPLp,abs_mul,abs_of_pos (zpow_pos hε_pos k)]
   have:=mul_le_mul_of_nonneg_right hεk_lo (abs_nonneg Lp0)
   rwa [div_mul_cancel₀ _ (abs_ne_zero.mpr hLp0_ne)] at this
 have hLp_hi:|Lp_ac| < ε*R:=by
   rw [show Lp_ac=ε^k*Lp0 from hPLp,abs_mul,abs_of_pos (zpow_pos hε_pos k)]
   have:=mul_lt_mul_of_pos_right hεk_hi (abs_pos.mpr hLp0_ne)
   rwa [mul_assoc,div_mul_cancel₀ _ (abs_ne_zero.mpr hLp0_ne)] at this
 have habs_prod:|Lp_ac| *|Lm_ac|=R^2:=by
   have hLpLm_ac:Lp_ac*Lm_ac=4*(A:ℝ)*(w1:ℝ):=by
     have hw1R:(w1:ℝ)=(A:ℝ)*(a:ℝ)^2+(B:ℝ)*(a:ℝ)*(c:ℝ) +(C:ℝ)*(c:ℝ)^2:=by exact_mod_cast hPw1
     have hdiscR:(B:ℝ)^2-4*(A:ℝ)*(C:ℝ)=(Δ:ℝ):=by exact_mod_cast hdiscABC
     simp only [Lp_ac,Lm_ac];linear_combination -4*(A:ℝ)*hw1R+(c:ℝ)^2*hdiscR-(c:ℝ)^2*hs_sq
   rw [← abs_mul,hLpLm_ac,hR_sq,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4),abs_of_pos hw1R_pos]
 have hLm_hi:|Lm_ac|≤R:=by
   have hmul:R*|Lm_ac|≤R*R:=by
     calc R*|Lm_ac|≤|Lp_ac| *|Lm_ac|:=mul_le_mul_of_nonneg_right hLp_lo (abs_nonneg _)
       _=R^2:=habs_prod
       _=R*R:=sq R
   exact le_of_mul_le_mul_left hmul hR_pos
 have hLm_lo:R/ε≤|Lm_ac|:=by
   have hmul:(ε*R)*(R/ε)≤(ε*R)*|Lm_ac|:=by
     have h1:(ε*R)*(R/ε)=R^2:=by field_simp [ne_of_gt hε_pos]
     rw [h1,← habs_prod];exact mul_le_mul_of_nonneg_right (le_of_lt hLp_hi) (abs_nonneg _)
   exact le_of_mul_le_mul_left hmul (mul_pos hε_pos hR_pos)
 have hcross_minus:Lp_ac*Lm_bd=2*(A:ℝ)*((t:ℝ)-s):=by
   have htR:(t:ℝ)=2*(A:ℝ)*(a:ℝ)*(b:ℝ) +(B:ℝ)*((a:ℝ)*(d:ℝ)+(b:ℝ)*(c:ℝ)) +2*(C:ℝ)*(c:ℝ)*(d:ℝ):=by exact_mod_cast hPt
   have hdetR:(a:ℝ)*(d:ℝ)-(b:ℝ)*(c:ℝ)=1:=by exact_mod_cast hPdet
   have hdiscR:(B:ℝ)^2-4*(A:ℝ)*(C:ℝ)=(Δ:ℝ):=by exact_mod_cast hdiscABC
   simp only [Lp_ac,Lm_bd];linear_combination -2*(A:ℝ)*htR-2*(A:ℝ)*s*hdetR +(c:ℝ)*(d:ℝ)*hdiscR-(c:ℝ)*(d:ℝ)*hs_sq
 have hcross_plus:Lm_ac*Lp_bd=2*(A:ℝ)*((t:ℝ)+s):=by
   have htR:(t:ℝ)=2*(A:ℝ)*(a:ℝ)*(b:ℝ) +(B:ℝ)*((a:ℝ)*(d:ℝ)+(b:ℝ)*(c:ℝ)) +2*(C:ℝ)*(c:ℝ)*(d:ℝ):=by exact_mod_cast hPt
   have hdetR:(a:ℝ)*(d:ℝ)-(b:ℝ)*(c:ℝ)=1:=by exact_mod_cast hPdet
   have hdiscR:(B:ℝ)^2-4*(A:ℝ)*(C:ℝ)=(Δ:ℝ):=by exact_mod_cast hdiscABC
   simp only [Lm_ac,Lp_bd];linear_combination -2*(A:ℝ)*htR+2*(A:ℝ)*s*hdetR +(c:ℝ)*(d:ℝ)*hdiscR-(c:ℝ)*(d:ℝ)*hs_sq
 have hXR_pos:(0:ℝ)<(X:ℝ):=by
   have:0<X:=by nlinarith only [hp300,hX]
   exact_mod_cast this
 let sqA:ℝ:=Real.sqrt |(A:ℝ)|
 let sqX:ℝ:=Real.sqrt (X:ℝ)
 have hsqA_pos:0< sqA:=sqrt_pos.mpr (abs_pos.mpr hAR_ne)
 have hsqX_pos:0< sqX:=sqrt_pos.mpr hXR_pos
 have hsqA2:sqA^2=|(A:ℝ)|:=sq_sqrt (abs_nonneg _)
 have hsqX2:sqX^2=(X:ℝ):=sq_sqrt (le_of_lt hXR_pos)
 have hR_lo:2*sqA*sqX≤R:=by
   have h1:(2*sqA*sqX)^2≤R^2:=by
     rw [hR_sq]
     have hXw1R:(X:ℝ)≤(w1:ℝ):=by exact_mod_cast (le_of_lt hXw1)
     calc (2*sqA*sqX)^2=4*sqA^2*sqX^2:=by ring
       _=4*|(A:ℝ)| *(X:ℝ):=by rw [hsqA2,hsqX2]
       _≤4*|(A:ℝ)| *(w1:ℝ):=by nlinarith only [abs_nonneg (A:ℝ),hXw1R]
   nlinarith only [h1,hR_pos,mul_pos hsqA_pos hsqX_pos]
 have hR_hi:R≤4*sqA*sqX:=by
   have h1:R^2≤(4*sqA*sqX)^2:=by
     rw [hR_sq]
     have hw14R:(w1:ℝ)≤4*(X:ℝ):=by
       have:w1≤4*X:=by omega
       exact_mod_cast this
     calc 4*|(A:ℝ)| *(w1:ℝ)≤4*|(A:ℝ)| *(4*(X:ℝ)):=by
           nlinarith only [abs_nonneg (A:ℝ),hw14R]
       _=16*sqA^2*sqX^2:=by rw [hsqA2,hsqX2];ring
       _=(4*sqA*sqX)^2:=by ring
   nlinarith only [h1,hR_pos,mul_pos hsqA_pos hsqX_pos]
 have hts_le:|(t:ℝ)-s|≤5*(X:ℝ)∧|(t:ℝ)+s|≤5*(X:ℝ):=by
   have ht_pos:(0:ℝ)<(t:ℝ):=by
     have:(0:ℤ)<t:=by
       simp only [t]
       have h1:10*p^2≤q:=le_trans hX hXq
       have h1Z:10*(p:ℤ)^2≤(q:ℤ):=by exact_mod_cast h1
       nlinarith only [hpZ,h1Z]
     exact_mod_cast this
   have ht_hi:(t:ℝ)≤4*(X:ℝ):=by
     have:t≤4*(X:ℤ):=by
       simp only [t]
       have hqZ:(q:ℤ)<2*(X:ℤ):=by exact_mod_cast hq2X
       linarith only [hqZ,hpZ]
     exact_mod_cast this
   have hs_le_X:s≤(X:ℝ):=by
     have hΔleX:(Δ:ℝ)≤(X:ℝ)^2:=by
       have h1:Δ≤(X:ℤ):=by
         have hXZ:10*(p:ℤ)^2≤(X:ℤ):=by exact_mod_cast hX
         nlinarith only [hpZ,hΔ_le,hXZ]
       have h2:(X:ℤ)≤(X:ℤ)^2:=by
         have h1X:(1:ℤ)≤(X:ℤ):=by
           have:1≤X:=by nlinarith only [hp300,hX]
           exact_mod_cast this
         nlinarith only [h1X]
       exact_mod_cast le_trans h1 h2
     calc s=Real.sqrt (Δ:ℝ):=rfl
       _≤Real.sqrt ((X:ℝ)^2):=sqrt_le_sqrt hΔleX
       _=(X:ℝ):=Real.sqrt_sq (le_of_lt hXR_pos)
   exact ⟨abs_le.mpr ⟨by linarith only [ht_pos,hs_le_X],by linarith only [ht_hi,hs_pos]⟩,abs_le.mpr ⟨by linarith only [ht_pos,hs_pos,hXR_pos],by linarith only [ht_hi,hs_le_X]⟩⟩
 have hLm_bd:|Lm_bd|≤5*sqA*sqX:=by
   have hmul:R*|Lm_bd|≤R*(5*sqA*sqX):=by
     calc R*|Lm_bd|≤|Lp_ac| *|Lm_bd|:=mul_le_mul_of_nonneg_right hLp_lo (abs_nonneg _)
       _=|Lp_ac*Lm_bd|:=(abs_mul _ _).symm
       _=2*|(A:ℝ)| *|(t:ℝ)-s|:=by rw [hcross_minus,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
       _≤2*|(A:ℝ)| *(5*(X:ℝ)):=by nlinarith only [abs_nonneg (A:ℝ),hts_le.1]
       _=(2*sqA*sqX)*(5*sqA*sqX):=by
           calc 2*|(A:ℝ)| *(5*(X:ℝ))=10*sqA^2*sqX^2:=by
                 rw [hsqA2,hsqX2];ring
             _=(2*sqA*sqX)*(5*sqA*sqX):=by ring
       _≤R*(5*sqA*sqX):=mul_le_mul_of_nonneg_right hR_lo (by positivity)
   exact le_of_mul_le_mul_left hmul hR_pos
 have hLp_bd:|Lp_bd|≤5*ε*sqA*sqX:=by
   have hRε_pos:0<R/ε:=div_pos hR_pos hε_pos
   have hmul:(R/ε)*|Lp_bd|≤(R/ε)*(5*ε*sqA*sqX):=by
     calc (R/ε)*|Lp_bd|≤|Lm_ac| *|Lp_bd| :=
           mul_le_mul_of_nonneg_right hLm_lo (abs_nonneg _)
       _=|Lm_ac*Lp_bd|:=(abs_mul _ _).symm
       _=2*|(A:ℝ)| *|(t:ℝ)+s|:=by rw [hcross_plus,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
       _≤2*|(A:ℝ)| *(5*(X:ℝ)):=by nlinarith only [abs_nonneg (A:ℝ),hts_le.2]
       _=(2*sqA*sqX)*(5*sqA*sqX):=by
           calc 2*|(A:ℝ)| *(5*(X:ℝ))=10*sqA^2*sqX^2:=by
                 rw [hsqA2,hsqX2];ring
             _=(2*sqA*sqX)*(5*sqA*sqX):=by ring
       _≤R*(5*sqA*sqX):=mul_le_mul_of_nonneg_right hR_lo (by positivity)
       _=(R/ε)*(5*ε*sqA*sqX):=by field_simp [ne_of_gt hε_pos]
   exact le_of_mul_le_mul_left hmul hRε_pos
 have hsqA_le_p2:sqA≤(p:ℝ)^2+4*(p:ℝ):=by
   have hA1R:(1:ℝ)≤|(A:ℝ)|:=by
     have:(1:ℤ)≤|A|:=by have:=abs_pos.mpr hA0;omega
     exact_mod_cast this
   have hsqA_le_A:sqA≤|(A:ℝ)|:=by nlinarith only [hsqA_pos,hsqA2,hA1R]
   have hA_le_p2:|(A:ℝ)|≤(p:ℝ)^2+4*(p:ℝ):=by
     have:|A|≤(p:ℤ)^2+4*(p:ℤ):=le_trans hA_le_Δ hΔ_le
     exact_mod_cast this
   exact le_trans hsqA_le_A hA_le_p2
 have hsqX_le:sqX≤(Nat.sqrt X:ℝ)+1:=by
   have hlt:X<(Nat.sqrt X+1)^2:=by simpa [sq] using Nat.lt_succ_sqrt X
   have hleR:(X:ℝ)≤((Nat.sqrt X:ℝ)+1)^2:=by exact_mod_cast le_of_lt hlt
   calc sqX=Real.sqrt (X:ℝ):=rfl
     _≤Real.sqrt (((Nat.sqrt X:ℝ)+1)^2):=sqrt_le_sqrt hleR
     _=(Nat.sqrt X:ℝ)+1:=Real.sqrt_sq (by positivity)
 have hac_bd:=recover_coord_bounds hA0 hBA hs_ge1 hε_gt1' hε_lt hsqA_pos hsqX_pos
   hsqA_le_p2 hsqX_le
   (by
     calc |Lp_ac|≤ε*R:=le_of_lt hLp_hi
       _≤ε*(4*sqA*sqX):=mul_le_mul_of_nonneg_left hR_hi (le_of_lt hε_pos)
       _≤5*ε*sqA*sqX:=by nlinarith only [mul_pos hε_pos (mul_pos hsqA_pos hsqX_pos)])
   (by
     calc |Lm_ac|≤R:=hLm_hi
       _≤4*sqA*sqX:=hR_hi
       _≤5*sqA*sqX:=by nlinarith only [mul_pos hsqA_pos hsqX_pos])
 have hbd_bd:=recover_coord_bounds hA0 hBA hs_ge1 hε_gt1' hε_lt hsqA_pos hsqX_pos
   hsqA_le_p2 hsqX_le hLp_bd hLm_bd
 exact ⟨(A,B,C),hred,a,b,c,d,hPdet,hac_bd.1,hbd_bd.1,hac_bd.2,hbd_bd.2,hPw1,hPw2,hPt⟩
private def sl2MulZ {r:ℕ} (g h:ZMod r × ZMod r × ZMod r × ZMod r) : ZMod r × ZMod r × ZMod r × ZMod r :=(g.1*h.1+g.2.1*h.2.2.1,g.1*h.2.1+g.2.1*h.2.2.2,g.2.2.1*h.1+g.2.2.2*h.2.2.1,g.2.2.1*h.2.1+g.2.2.2*h.2.2.2)
private def sl2InvZ {r:ℕ} (g:ZMod r × ZMod r × ZMod r × ZMod r) : ZMod r × ZMod r × ZMod r × ZMod r :=(g.2.2.2,-g.2.1,-g.2.2.1,g.1)
private def formActZ {r:ℕ} (f:ZMod r × ZMod r × ZMod r) (g:ZMod r × ZMod r × ZMod r × ZMod r):ZMod r × ZMod r × ZMod r :=(f.1*g.1^2+f.2.1*g.1*g.2.2.1+f.2.2*g.2.2.1^2,2*f.1*g.1*g.2.1+f.2.1*(g.1*g.2.2.2+g.2.1*g.2.2.1) +2*f.2.2*g.2.2.1*g.2.2.2,f.1*g.2.1^2+f.2.1*g.2.1*g.2.2.2+f.2.2*g.2.2.2^2)
private lemma sl2MulZ_mem {r:ℕ} [NeZero r] {g h:ZMod r × ZMod r × ZMod r × ZMod r} (hg:g∈SL2 r) (hh:h∈SL2 r):sl2MulZ g h∈SL2 r:=by
 simp only [SL2,mem_filter,mem_univ,true_and] at hg hh ⊢;simp only [sl2MulZ]
 calc (g.1*h.1+g.2.1*h.2.2.1)*(g.2.2.1*h.2.1+g.2.2.2*h.2.2.2) -
       (g.1*h.2.1+g.2.1*h.2.2.2)*(g.2.2.1*h.1+g.2.2.2*h.2.2.1)
     = (g.1*g.2.2.2-g.2.1*g.2.2.1)*(h.1*h.2.2.2-h.2.1*h.2.2.1):=by ring
   _=1*1:=by rw [hg,hh]
   _=1:=one_mul 1
private lemma sl2InvZ_mem {r:ℕ} [NeZero r] {g:ZMod r × ZMod r × ZMod r × ZMod r} (hg:g∈SL2 r):sl2InvZ g∈SL2 r:=by
 simp only [SL2,mem_filter,mem_univ,true_and] at hg ⊢;simp only [sl2InvZ];linear_combination hg
private lemma sl2MulZ_inv_right {r:ℕ} [NeZero r] {g h:ZMod r × ZMod r × ZMod r × ZMod r} (hh:h∈SL2 r):sl2MulZ (sl2MulZ g h) (sl2InvZ h)=g:=by
 simp only [SL2,mem_filter,mem_univ,true_and] at hh
 rcases g with ⟨a,b,c,d⟩
 simp only [sl2MulZ,sl2InvZ]
 refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
 · linear_combination a*hh
 · linear_combination b*hh
 · linear_combination c*hh
 · linear_combination d*hh
private lemma sl2MulZ_inv_left_right {r:ℕ} [NeZero r] {g h:ZMod r × ZMod r × ZMod r × ZMod r} (hh:h∈SL2 r) : sl2MulZ (sl2MulZ g (sl2InvZ h)) h=g:=by
 simp only [SL2,mem_filter,mem_univ,true_and] at hh
 rcases g with ⟨a,b,c,d⟩
 simp only [sl2MulZ,sl2InvZ]
 refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
 · linear_combination a*hh
 · linear_combination b*hh
 · linear_combination c*hh
 · linear_combination d*hh
private lemma formActZ_mul {r:ℕ} (f:ZMod r × ZMod r × ZMod r) (g h:ZMod r × ZMod r × ZMod r × ZMod r) : formActZ (formActZ f g) h=formActZ f (sl2MulZ g h):=by
 simp only [formActZ,sl2MulZ]
 refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
private lemma formActZ_one {r:ℕ} (f:ZMod r × ZMod r × ZMod r) : formActZ f (1,0,0,1)=f:=by
 rcases f with ⟨a,b,c⟩
 simp [formActZ]
private lemma formActZ_inv_cancel {r:ℕ} [NeZero r] (f:ZMod r × ZMod r × ZMod r) {g:ZMod r × ZMod r × ZMod r × ZMod r} (hg:g∈SL2 r) : formActZ (formActZ f g) (sl2InvZ g)=f:=by
 rw [formActZ_mul];simp only [SL2,mem_filter,mem_univ,true_and] at hg
 have h1:sl2MulZ g (sl2InvZ g)=(1,0,0,1):=by
   simp only [sl2MulZ,sl2InvZ]
   refine Prod.ext ?_ (Prod.ext (by ring) (Prod.ext (by ring) ?_))
   · linear_combination hg
   · linear_combination hg
 rw [h1,formActZ_one]
private lemma formActZ_disc {r:ℕ} [NeZero r] (f:ZMod r × ZMod r × ZMod r) {g:ZMod r × ZMod r × ZMod r × ZMod r} (hg:g∈SL2 r) : (formActZ f g).2.1^2-4*(formActZ f g).1*(formActZ f g).2.2 =f.2.1^2-4*f.1*f.2.2:=by
 simp only [SL2,mem_filter,mem_univ,true_and] at hg;simp only [formActZ]
 have hpol : (2*f.1*g.1*g.2.1+f.2.1*(g.1*g.2.2.2+g.2.1*g.2.2.1) +2*f.2.2*g.2.2.1*g.2.2.2)^2 - 4*(f.1*g.1^2+f.2.1*g.1*g.2.2.1+f.2.2*g.2.2.1^2) *(f.1*g.2.1^2+f.2.1*g.2.1*g.2.2.2+f.2.2*g.2.2.2^2) =(g.1*g.2.2.2-g.2.1*g.2.2.1)^2*(f.2.1^2-4*f.1*f.2.2):=by ring
 rw [hpol,hg];ring
private lemma zmod_natCast_ne_zero_of_pos_lt {r:ℕ} [Fact r.Prime] {n:ℕ} (hpos:0<n) (hlt:n<r):(n:ZMod r)≠0:=by
 intro h0
 have hdvd:r∣n:=(ZMod.natCast_eq_zero_iff n r).mp h0
 exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
private lemma zmod_intCast_ne_zero_of_pos_lt {r:ℕ} [Fact r.Prime] {n:ℤ} (hpos:0<n) (hlt:n<(r:ℤ)):(n:ZMod r)≠0:=by
 lift n to ℕ using le_of_lt hpos
 have hpos':0<n:=by exact_mod_cast hpos
 have hlt':n<r:=by exact_mod_cast hlt
 simpa using zmod_natCast_ne_zero_of_pos_lt (r:=r) hpos' hlt'
private lemma exists_sq_eq_add_mul_sq {r:ℕ} [Fact r.Prime] (α β:ZMod r) (hβ:β≠0) : ∃ x y:ZMod r,x^2=α+β*y^2:=by
 let S:Finset (ZMod r):=(univ:Finset (ZMod r)).image (fun x=>x^2)
 have h0S:(0:ZMod r)∈S:=by
   simp only [S,Finset.mem_image,mem_univ,true_and]
   exact ⟨0,by ring⟩
 have hS_lb:r+1≤2*S.card:=by
   have hpart:(univ:Finset (ZMod r)).card =∑ y∈S,((univ:Finset (ZMod r)).filter (fun x=>x^2=y)).card:=by
     refine card_eq_sum_card_fiberwise ?_
     intro x _;exact mem_image_of_mem _ (mem_univ x)
   rw [card_univ,ZMod.card,← add_sum_erase _ _ h0S] at hpart
   have h0card:((univ:Finset (ZMod r)).filter (fun x:ZMod r=>x^2=0)).card=1:=by
     have hset:(univ:Finset (ZMod r)).filter (fun x:ZMod r=>x^2=0)={0}:=by
       ext x
       simp [sq]
     rw [hset,card_singleton]
   have hle2:∀ y∈S.erase 0,((univ:Finset (ZMod r)).filter (fun x:ZMod r=>x^2=y)).card≤2:=by
     intro y hy
     have hyS:y∈S:=mem_of_mem_erase hy
     simp only [S,Finset.mem_image,mem_univ,true_and] at hyS
     rcases hyS with ⟨x0,hx0⟩
     have hsub:(univ:Finset (ZMod r)).filter (fun x:ZMod r=>x^2=y) ⊆
         ({x0,-x0}:Finset (ZMod r)):=by
       intro x hx;simp only [mem_filter,mem_univ,true_and] at hx
       have hdiff:(x-x0)*(x+x0)=0:=by linear_combination hx-hx0
       rcases mul_eq_zero.mp hdiff with h1 | h2
       · simp [sub_eq_zero.mp h1]
       · simp [eq_neg_of_add_eq_zero_left h2]
     exact le_trans (card_le_card hsub) (card_le_two)
   have hsum_le:∑ y∈S.erase 0,((univ:Finset (ZMod r)).filter (fun x:ZMod r=>x^2=y)).card ≤ 2*(S.erase 0).card:=by
     calc ∑ y∈S.erase 0,
           ((univ:Finset (ZMod r)).filter (fun x:ZMod r=>x^2=y)).card
         ≤ ∑ _y∈S.erase 0,2:=sum_le_sum hle2
       _=(S.erase 0).card*2:=by simp
       _=2*(S.erase 0).card:=mul_comm _ _
   have herase:(S.erase 0).card=S.card-1:=card_erase_of_mem h0S
   have hSpos:1≤S.card:=card_pos.mpr ⟨0,h0S⟩
   omega
 let T:Finset (ZMod r):=S.image (fun s=>α+β*s)
 have hTcard:T.card=S.card:=by
   refine card_image_of_injective S ?_
   intro s1 s2 heq
   have h1:β*s1=β*s2:=add_left_cancel heq
   exact mul_left_cancel₀ hβ h1
 have hle_univ:(S∪T).card≤r:=by
   calc (S∪T).card≤(univ:Finset (ZMod r)).card:=card_le_univ _
     _=r:=by rw [card_univ,ZMod.card]
 have hinter_pos:0<(S∩T).card:=by
   have h:=card_union_add_card_inter S T
   omega
 obtain ⟨z,hz⟩:=card_pos.mp hinter_pos
 rcases Finset.mem_inter.mp hz with ⟨hzS,hzT⟩
 simp only [S,Finset.mem_image,mem_univ,true_and] at hzS;simp only [T,Finset.mem_image] at hzT
 rcases hzS with ⟨x,hx⟩
 rcases hzT with ⟨s,hsS,hs_eq⟩
 simp only [S,Finset.mem_image,mem_univ,true_and] at hsS
 rcases hsS with ⟨y,hy⟩
 refine ⟨x,y,?_⟩
 rw [hx,← hs_eq,hy]
private lemma formActZ_transitive {r:ℕ} [Fact r.Prime] (hr2:2<r) {Δr Ar Br Cr w1 t w2:ZMod r} (hΔ:Δr≠0) (hA:Ar≠0) (hdisc1:Br^2-4*Ar*Cr=Δr) (hdisc2:t^2-4*w1*w2=Δr) : ∃ g∈SL2 r,formActZ (Ar,Br,Cr) g=(w1,t,w2):=by
 have h2:(2:ZMod r)≠0:=by simpa using zmod_natCast_ne_zero_of_pos_lt (r:=r) (n:=2) (by omega) hr2
 have h4:(4:ZMod r)≠0:=by
   have:(4:ZMod r)=2*2:=by norm_num
   rw [this];exact mul_ne_zero h2 h2
 have hrep:∃ u v:ZMod r,w1*u^2+t*u*v+w2*v^2=Ar:=by
   by_cases hw1:w1=0
   · subst hw1
     have ht0:t≠0:=by
       intro ht;rw [ht] at hdisc2
       simp only [zero_pow (by norm_num:2≠0),mul_zero,zero_mul,sub_zero] at hdisc2
       exact hΔ hdisc2.symm
     refine ⟨(Ar-w2)*t⁻¹,1,?_⟩
     have hmul:t*((Ar-w2)*t⁻¹)=Ar-w2:=by rw [mul_comm,mul_assoc,inv_mul_cancel₀ ht0,mul_one]
     calc 0*((Ar-w2)*t⁻¹)^2+t*((Ar-w2)*t⁻¹)*1+w2*1^2
         = t*((Ar-w2)*t⁻¹)+w2:=by ring
       _=(Ar-w2)+w2:=by rw [hmul]
       _=Ar:=by ring
   · obtain ⟨X,v,hXv⟩:=exists_sq_eq_add_mul_sq (r:=r) (4*w1*Ar) Δr hΔ
     have h2w1:2*w1≠0:=mul_ne_zero h2 hw1
     have h4w1:4*w1≠0:=mul_ne_zero h4 hw1
     let u:ZMod r:=(X-t*v)*(2*w1)⁻¹
     have h2w1u:2*w1*u+t*v=X:=by
       simp only [u]
       have:2*w1*((X-t*v)*(2*w1)⁻¹)=X-t*v:=by rw [mul_comm (2*w1),mul_assoc,inv_mul_cancel₀ h2w1,mul_one]
       rw [this];ring
     refine ⟨u,v,?_⟩
     apply mul_left_cancel₀ h4w1
     calc 4*w1*(w1*u^2+t*u*v+w2*v^2)
         = (2*w1*u+t*v)^2-(t^2-4*w1*w2)*v^2:=by ring
       _=X^2 - Δr*v^2:=by rw [h2w1u,hdisc2]
       _=4*w1*Ar:=by linear_combination hXv
 obtain ⟨u,v,huv⟩:=hrep
 have huv_ne:u≠0∨v≠0:=by
   by_contra h
   push Not at h
   rw [h.1,h.2] at huv;simp at huv;exact hA huv.symm
 have hex_g1:∃ g1∈SL2 r,g1.1=u∧g1.2.2.1=v:=by
   by_cases hu:u≠0
   · refine ⟨(u,0,v,u⁻¹),?_,rfl,rfl⟩
     simp only [SL2,mem_filter,mem_univ,true_and];simp [mul_inv_cancel₀ hu]
   · push Not at hu
     have hv:v≠0:=huv_ne.resolve_left (by simp [hu])
     refine ⟨(0,-v⁻¹,v,0),?_,hu.symm,rfl⟩
     simp only [SL2,mem_filter,mem_univ,true_and];simp [inv_mul_cancel₀ hv]
 obtain ⟨g1,hg1,hg1u,hg1v⟩:=hex_g1
 set f1:=formActZ (w1,t,w2) g1 with hf1_def
 have hf1A:f1.1=Ar:=by
   simp only [hf1_def,formActZ,hg1u,hg1v];exact huv
 have hf1disc:f1.2.1^2-4*f1.1*f1.2.2=Δr:=by
   rw [hf1_def,formActZ_disc _ hg1];exact hdisc2
 have h2A:2*Ar≠0:=mul_ne_zero h2 hA
 have h4A:4*Ar≠0:=mul_ne_zero h4 hA
 let k:ZMod r:=(Br-f1.2.1)*(2*Ar)⁻¹
 let g2:ZMod r × ZMod r × ZMod r × ZMod r:=(1,k,0,1)
 have hg2:g2∈SL2 r:=by simp [SL2,g2]
 have hf2_eq:formActZ f1 g2=(Ar,Br,Cr):=by
   have hdisc_f2:(formActZ f1 g2).2.1^2-4*(formActZ f1 g2).1*(formActZ f1 g2).2.2=Δr:=by
     rw [formActZ_disc _ hg2];exact hf1disc
   have h1:(formActZ f1 g2).1=Ar:=by simp [formActZ,g2,hf1A]
   have h2':(formActZ f1 g2).2.1=Br:=by
     simp only [formActZ,g2,hf1A,k]
     have hmul:2*Ar*((Br-f1.2.1)*(2*Ar)⁻¹)=Br-f1.2.1:=by rw [mul_comm (2*Ar),mul_assoc,inv_mul_cancel₀ h2A,mul_one]
     calc 2*Ar*1*((Br-f1.2.1)*(2*Ar)⁻¹)+f1.2.1*(1*1+(Br-f1.2.1)*(2*Ar)⁻¹*0) +
           2*f1.2.2*0*1
         = 2*Ar*((Br-f1.2.1)*(2*Ar)⁻¹)+f1.2.1:=by ring
       _=(Br-f1.2.1)+f1.2.1:=by rw [hmul]
       _=Br:=by ring
   have h3:(formActZ f1 g2).2.2=Cr:=by
     rw [h1,h2'] at hdisc_f2
     have hmul:4*Ar*(formActZ f1 g2).2.2=4*Ar*Cr:=by linear_combination hdisc1-hdisc_f2
     exact mul_left_cancel₀ h4A hmul
   exact Prod.ext h1 (Prod.ext h2' h3)
 let g:=sl2InvZ (sl2MulZ g1 g2)
 refine ⟨g,sl2InvZ_mem (sl2MulZ_mem hg1 hg2),?_⟩
 have hact:formActZ (w1,t,w2) (sl2MulZ g1 g2)=(Ar,Br,Cr):=by rw [← formActZ_mul,← hf1_def,hf2_eq]
 rw [← hact];exact formActZ_inv_cancel (w1,t,w2) (sl2MulZ_mem hg1 hg2)
private lemma ratio_eq_variety_ratio {r:ℕ} [Fact r.Prime] (hr2:2<r) {Δr Ar Br Cr:ZMod r} (hΔ:Δr≠0) (hA:Ar≠0) (hdisc:Br^2-4*Ar*Cr=Δr) (P:ZMod r × ZMod r × ZMod r→Prop) [DecidablePred P] :
   let V:=(univ:Finset (ZMod r × ZMod r × ZMod r)).filter
     (fun y=>y.2.1^2-4*y.1*y.2.2=Δr)
   let Ω:=(SL2 r).filter (fun g=>P (formActZ (Ar,Br,Cr) g))
   let S:=V.filter P
   (Ω.card:ℝ)/((SL2 r).card:ℝ)=(S.card:ℝ)/(V.card:ℝ):=by
 intro V Ω S
 let f0:ZMod r × ZMod r × ZMod r:=(Ar,Br,Cr)
 let c:ℕ:=((SL2 r).filter (fun g=>formActZ f0 g=f0)).card
 have hfiber_eq:∀ y∈V,((SL2 r).filter (fun g=>formActZ f0 g=y)).card=c:=by
   intro y hy;simp only [V,mem_filter,mem_univ,true_and] at hy
   obtain ⟨h,hh,hhy⟩:=formActZ_transitive hr2 hΔ hA hdisc hy
   have hhy':formActZ f0 h=y:=hhy
   symm
   refine card_bij (fun g _=>sl2MulZ g h) ?_ ?_ ?_
   · intro g hg
     simp only [mem_filter] at hg ⊢
     refine ⟨sl2MulZ_mem hg.1 hh,?_⟩
     rw [← formActZ_mul,hg.2,hhy']
   · intro g1 _ g2 _ heq
     have:=congrArg (fun x=>sl2MulZ x (sl2InvZ h)) heq
     simpa [sl2MulZ_inv_right hh] using this
   · intro g' hg'
     simp only [mem_filter] at hg'
     refine ⟨sl2MulZ g' (sl2InvZ h),?_,sl2MulZ_inv_left_right hh⟩
     simp only [mem_filter]
     refine ⟨sl2MulZ_mem hg'.1 (sl2InvZ_mem hh),?_⟩
     rw [← formActZ_mul,hg'.2,← hhy',formActZ_inv_cancel f0 hh]
 have hSL2_card:(SL2 r).card=V.card*c:=by
   have hpart:(SL2 r).card =∑ y∈V,((SL2 r).filter (fun g=>formActZ f0 g=y)).card:=by
     refine card_eq_sum_card_fiberwise ?_
     intro g hg;rw [Finset.mem_coe] at hg ⊢;simp only [V,mem_filter,mem_univ,true_and];rw [formActZ_disc f0 hg];exact hdisc
   rw [hpart,sum_congr rfl hfiber_eq,sum_const,smul_eq_mul]
 have hΩ_card:Ω.card=S.card*c:=by
   have hpart:Ω.card =∑ y∈S,(Ω.filter (fun g=>formActZ f0 g=y)).card:=by
     refine card_eq_sum_card_fiberwise ?_
     intro g hg;rw [Finset.mem_coe] at hg ⊢;simp only [Ω,mem_filter] at hg;simp only [S,V,mem_filter,mem_univ,true_and]
     refine ⟨?_,hg.2⟩
     rw [formActZ_disc f0 hg.1];exact hdisc
   have hfibS:∀ y∈S,(Ω.filter (fun g=>formActZ f0 g=y)).card=c:=by
     intro y hy;simp only [S,mem_filter] at hy
     have heq:Ω.filter (fun g=>formActZ f0 g=y) =(SL2 r).filter (fun g=>formActZ f0 g=y):=by
       ext g
       simp only [Ω,mem_filter]
       constructor
       · intro h;exact ⟨h.1.1,h.2⟩
       · intro h;exact ⟨⟨h.1,h.2 ▸ hy.2⟩,h.2⟩
     rw [heq];exact hfiber_eq y hy.1
   rw [hpart,sum_congr rfl hfibS,sum_const,smul_eq_mul]
 have hSL2_pos:0<(SL2 r).card:=by
   rw [sl2_card_prime]
   have hr:r.Prime:=Fact.out
   have h1:1<r^2:=by nlinarith [hr.two_le]
   have h2:0<r^2-1:=Nat.sub_pos_of_lt h1
   exact Nat.mul_pos hr.pos h2
 have hc_ne:(c:ℝ)≠0:=by
   have:c≠0:=by
     intro hc0;rw [hc0,mul_zero] at hSL2_card;omega
   exact Nat.cast_ne_zero.mpr this
 rw [hΩ_card,hSL2_card];push_cast;exact mul_div_mul_right (S.card:ℝ) (V.card:ℝ) hc_ne
private lemma card_sq_eq_zmod {r:ℕ} [Fact r.Prime] (hr2:2<r) (d:ℤ) (hd:(d:ZMod r)≠0) : (((univ:Finset (ZMod r)).filter (fun t=>t^2=(d:ZMod r))).card:ℤ) =1+jacobiSym d r:=by
 rw [← jacobiSym.legendreSym.to_jacobiSym r d]
 have h2:(2:ZMod r)≠0:=by simpa using zmod_natCast_ne_zero_of_pos_lt (r:=r) (n:=2) (by omega) hr2
 by_cases hsq:IsSquare (d:ZMod r)
 · have hleg:legendreSym r d=1:=(legendreSym.eq_one_iff r hd).mpr hsq
   rw [hleg]
   rcases hsq with ⟨s,hs⟩
   have hs2:s^2=(d:ZMod r):=by rw [sq,← hs]
   have hs0:s≠0:=by
     intro h0;rw [h0] at hs2
     simp only [zero_pow (by norm_num:2≠0)] at hs2
     exact hd hs2.symm
   have hsne:s≠-s:=by
     intro h
     have:2*s=0:=by linear_combination h
     exact (mul_ne_zero h2 hs0) this
   have hset:(univ:Finset (ZMod r)).filter (fun t=>t^2=(d:ZMod r)) =({s,-s}:Finset (ZMod r)):=by
     ext t
     simp only [mem_filter,mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
     constructor
     · intro ht
       have hdiff:(t-s)*(t+s)=0:=by linear_combination ht-hs2
       rcases mul_eq_zero.mp hdiff with h1 | h2'
       · exact Or.inl (sub_eq_zero.mp h1)
       · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
     · rintro (rfl | rfl)
       · exact hs2
       · linear_combination hs2
   rw [hset,card_pair hsne];norm_num
 · have hleg:legendreSym r d=-1:=(legendreSym.eq_neg_one_iff r).mpr hsq
   rw [hleg]
   have hset:(univ:Finset (ZMod r)).filter (fun t=>t^2=(d:ZMod r))=∅:=by
     ext t
     simp only [mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false]
     intro ht
     exact hsq ⟨t,by rw [← ht,sq]⟩
   rw [hset,card_empty];norm_num
private lemma jacobiSym_eq_one_or_neg_one {r:ℕ} [Fact r.Prime] (d:ℤ) (hd:(d:ZMod r)≠0) : jacobiSym d r=1∨jacobiSym d r=-1:=by
 rw [← jacobiSym.legendreSym.to_jacobiSym r d]
 by_cases hsq:IsSquare (d:ZMod r)
 · exact Or.inl ((legendreSym.eq_one_iff r hd).mpr hsq)
 · exact Or.inr ((legendreSym.eq_neg_one_iff r).mpr hsq)
private lemma card_variety_zmod {r:ℕ} [Fact r.Prime] (hr2:2<r) (Δ:ℤ) (hΔ:(Δ:ZMod r)≠0) : ((((univ:Finset (ZMod r × ZMod r × ZMod r)).filter (fun y=>y.2.1^2-4*y.1*y.2.2=(Δ:ZMod r))).card:ℕ):ℤ) =(r:ℤ)*((r:ℤ)+jacobiSym Δ r):=by
 have h2:(2:ZMod r)≠0:=by simpa using zmod_natCast_ne_zero_of_pos_lt (r:=r) (n:=2) (by omega) hr2
 have h4:(4:ZMod r)≠0:=by
   have:(4:ZMod r)=2*2:=by norm_num
   rw [this];exact mul_ne_zero h2 h2
 set V:=(univ:Finset (ZMod r × ZMod r × ZMod r)).filter
   (fun y=>y.2.1^2-4*y.1*y.2.2=(Δ:ZMod r))
 have hsplit:=(card_filter_add_card_filter_not (s:=V) (p:=fun y:ZMod r × ZMod r × ZMod r=>y.1=0)).symm
 let Sq:=(univ:Finset (ZMod r)).filter (fun t=>t^2=(Δ:ZMod r))
 have h0:(V.filter (fun y=>y.1=0)).card=Sq.card*r:=by
   have hT:(Sq ×ˢ (univ:Finset (ZMod r))).card=Sq.card*r:=by simp [card_product,ZMod.card]
   rw [← hT]
   refine card_bij (fun y _=>(y.2.1,y.2.2)) ?_ ?_ ?_
   · intro y hy
     simp only [V,mem_filter,mem_univ,true_and] at hy;simp only [mem_product,Sq,mem_filter,mem_univ,true_and,and_true];rw [hy.2] at hy;simpa using hy.1
   · intro y1 hy1 y2 hy2 heq
     simp only [V,mem_filter,mem_univ,true_and] at hy1 hy2;simp only [Prod.mk.injEq] at heq;exact Prod.ext (hy1.2.trans hy2.2.symm) (Prod.ext heq.1 heq.2)
   · intro tw htw
     simp only [mem_product,Sq,mem_filter,mem_univ,true_and,and_true] at htw
     refine ⟨(0,tw.1,tw.2),?_,rfl⟩
     simp [V,htw]
 have h1:(V.filter (fun y=>¬ y.1=0)).card=(r-1)*r:=by
   let NZ:=(univ:Finset (ZMod r)).filter (fun x=>x≠0)
   have hT:(NZ ×ˢ (univ:Finset (ZMod r))).card=(r-1)*r:=by simp [NZ,card_product,card_ne_zero_zmod,ZMod.card]
   rw [← hT]
   refine card_bij (fun y _=>(y.1,y.2.1)) ?_ ?_ ?_
   · intro y hy
     simp only [V,mem_filter,mem_univ,true_and] at hy;simp [NZ,hy.2]
   · intro y1 hy1 y2 hy2 heq
     simp only [V,mem_filter,mem_univ,true_and] at hy1 hy2;simp only [Prod.mk.injEq] at heq
     have h4w:4*y1.1≠0:=mul_ne_zero h4 hy1.2
     have hw2:y1.2.2=y2.2.2:=by
       apply mul_left_cancel₀ h4w
       have h_eq1:4*y1.1*y1.2.2=y1.2.1^2-(Δ:ZMod r):=by linear_combination -hy1.1
       have h_eq2:4*y1.1*y2.2.2=y1.2.1^2-(Δ:ZMod r):=by rw [heq.1,heq.2];linear_combination -hy2.1
       exact h_eq1.trans h_eq2.symm
     exact Prod.ext heq.1 (Prod.ext heq.2 hw2)
   · intro wt hwt
     simp only [mem_product,NZ,mem_filter,mem_univ,true_and,and_true] at hwt
     have h4w:4*wt.1≠0:=mul_ne_zero h4 hwt
     refine ⟨(wt.1,wt.2,(wt.2^2-(Δ:ZMod r))*(4*wt.1)⁻¹),?_,rfl⟩
     simp only [V,mem_filter,mem_univ,true_and]
     refine ⟨?_,hwt⟩
     have hmul:4*wt.1*((wt.2^2-(Δ:ZMod r))*(4*wt.1)⁻¹) =wt.2^2-(Δ:ZMod r):=by rw [mul_comm (4*wt.1),mul_assoc,inv_mul_cancel₀ h4w,mul_one]
     rw [hmul];ring
 have hSq:(Sq.card:ℤ)=1+jacobiSym Δ r:=card_sq_eq_zmod hr2 Δ hΔ
 have hr1:1≤r:=by omega
 rw [hsplit,h0,h1];push_cast;rw [Nat.cast_sub hr1,hSq];push_cast;ring
private lemma card_variety_fixed_t {r:ℕ} [Fact r.Prime] (hr2:2<r) {Δr t0:ZMod r} (ht0:t0^2 - Δr≠0) : (((univ:Finset (ZMod r × ZMod r × ZMod r)).filter (fun y=>y.2.1^2-4*y.1*y.2.2=Δr)).filter (fun y=>y.2.1=t0)).card=r-1:=by
 have h2:(2:ZMod r)≠0:=by simpa using zmod_natCast_ne_zero_of_pos_lt (r:=r) (n:=2) (by omega) hr2
 have h4:(4:ZMod r)≠0:=by
   have:(4:ZMod r)=2*2:=by norm_num
   rw [this];exact mul_ne_zero h2 h2
 let NZ:=(univ:Finset (ZMod r)).filter (fun x=>x≠0)
 rw [← card_ne_zero_zmod r]
 refine card_bij (fun y _=>y.1) ?_ ?_ ?_
 · intro y hy
   simp only [mem_filter,mem_univ,true_and] at hy ⊢
   intro hw1;rw [hw1,hy.2] at hy
   have:t0^2 - Δr=0:=by linear_combination hy.1
   exact ht0 this
 · intro y1 hy1 y2 hy2 heq
   simp only [mem_filter,mem_univ,true_and] at hy1 hy2
   have hw1:y1.1≠0:=by
     intro h0;rw [h0,hy1.2] at hy1
     exact ht0 (by linear_combination hy1.1)
   have h4w:4*y1.1≠0:=mul_ne_zero h4 hw1
   have hw2:y1.2.2=y2.2.2:=by
     apply mul_left_cancel₀ h4w
     have h1:4*y1.1*y1.2.2=t0^2 - Δr:=by rw [← hy1.2];linear_combination -hy1.1
     have h2':4*y1.1*y2.2.2=t0^2 - Δr:=by rw [heq,← hy2.2];linear_combination -hy2.1
     exact h1.trans h2'.symm
   exact Prod.ext heq (Prod.ext (hy1.2.trans hy2.2.symm) hw2)
 · intro w1 hw1
   simp only [mem_filter,mem_univ,true_and] at hw1
   have h4w:4*w1≠0:=mul_ne_zero h4 hw1
   refine ⟨(w1,t0,(t0^2 - Δr)*(4*w1)⁻¹),?_,rfl⟩
   simp only [mem_filter,mem_univ,true_and]
   refine ⟨?_,trivial⟩
   have hmul:4*w1*((t0^2 - Δr)*(4*w1)⁻¹)=t0^2 - Δr:=by rw [mul_comm (4*w1),mul_assoc,inv_mul_cancel₀ h4w,mul_one]
   rw [hmul];ring
private lemma card_variety_w1_or_w2_zero {r:ℕ} [Fact r.Prime] (hr2:2<r) (Δ:ℤ) (hΔ:(Δ:ZMod r)≠0) : (((((univ:Finset (ZMod r × ZMod r × ZMod r)).filter (fun y=>y.2.1^2-4*y.1*y.2.2=(Δ:ZMod r))).filter (fun y=>y.1=0∨y.2.2=0)).card:ℕ):ℤ) =(2*(r:ℤ)-1)*(1+jacobiSym Δ r):=by
 set V:=(univ:Finset (ZMod r × ZMod r × ZMod r)).filter
   (fun y=>y.2.1^2-4*y.1*y.2.2=(Δ:ZMod r))
 set E1:=V.filter (fun y=>y.1=0)
 set E2:=V.filter (fun y=>y.2.2=0)
 let Sq:=(univ:Finset (ZMod r)).filter (fun t=>t^2=(Δ:ZMod r))
 have hunion:V.filter (fun y=>y.1=0∨y.2.2=0)=E1∪E2:=by ext y;simp [E1,E2,and_or_left]
 have hE1:E1.card=Sq.card*r:=by
   have hT:(Sq ×ˢ (univ:Finset (ZMod r))).card=Sq.card*r:=by simp [card_product,ZMod.card]
   rw [← hT]
   refine card_bij (fun y _=>(y.2.1,y.2.2)) ?_ ?_ ?_
   · intro y hy
     simp only [E1,V,mem_filter,mem_univ,true_and] at hy;simp only [mem_product,Sq,mem_filter,mem_univ,true_and,and_true];rw [hy.2] at hy;simpa using hy.1
   · intro y1 hy1 y2 hy2 heq
     simp only [E1,V,mem_filter,mem_univ,true_and] at hy1 hy2;simp only [Prod.mk.injEq] at heq;exact Prod.ext (hy1.2.trans hy2.2.symm) (Prod.ext heq.1 heq.2)
   · intro tw htw
     simp only [mem_product,Sq,mem_filter,mem_univ,true_and,and_true] at htw
     refine ⟨(0,tw.1,tw.2),?_,rfl⟩
     simp [E1,V,htw]
 have hE2:E2.card=Sq.card*r:=by
   have hT:(Sq ×ˢ (univ:Finset (ZMod r))).card=Sq.card*r:=by simp [card_product,ZMod.card]
   rw [← hT]
   refine card_bij (fun y _=>(y.2.1,y.1)) ?_ ?_ ?_
   · intro y hy
     simp only [E2,V,mem_filter,mem_univ,true_and] at hy;simp only [mem_product,Sq,mem_filter,mem_univ,true_and,and_true];rw [hy.2] at hy;simpa using hy.1
   · intro y1 hy1 y2 hy2 heq
     simp only [E2,V,mem_filter,mem_univ,true_and] at hy1 hy2;simp only [Prod.mk.injEq] at heq;exact Prod.ext heq.2 (Prod.ext heq.1 (hy1.2.trans hy2.2.symm))
   · intro tw htw
     simp only [mem_product,Sq,mem_filter,mem_univ,true_and,and_true] at htw
     refine ⟨(tw.2,tw.1,0),?_,rfl⟩
     simp [E2,V,htw]
 have hE12:(E1∩E2).card=Sq.card:=by
   refine card_bij (fun y _=>y.2.1) ?_ ?_ ?_
   · intro y hy
     simp only [Finset.mem_inter,E1,E2,V,mem_filter,mem_univ,true_and] at hy;simp only [Sq,mem_filter,mem_univ,true_and];rw [hy.1.2] at hy;simpa using hy.1.1
   · intro y1 hy1 y2 hy2 heq
     simp only [Finset.mem_inter,E1,E2,V,mem_filter,mem_univ,true_and] at hy1 hy2;exact Prod.ext (hy1.1.2.trans hy2.1.2.symm) (Prod.ext heq (hy1.2.2.trans hy2.2.2.symm))
   · intro t ht
     simp only [Sq,mem_filter,mem_univ,true_and] at ht
     refine ⟨(0,t,0),?_,rfl⟩
     simp [E1,E2,V,ht]
 have hinc:=card_union_add_card_inter E1 E2
 rw [hunion]
 have hSq:(Sq.card:ℤ)=1+jacobiSym Δ r:=card_sq_eq_zmod hr2 Δ hΔ
 have hZ:((E1∪E2).card:ℤ)+((E1∩E2).card:ℤ)=(E1.card:ℤ)+(E2.card:ℤ):=by
   exact_mod_cast hinc
 rw [hE1,hE2,hE12] at hZ;push_cast at hZ;rw [hSq] at hZ;linarith
private lemma card_variety_t_sq_eq {r:ℕ} [Fact r.Prime] (hr2:2<r) (Δ Δ':ℤ) (hΔ':(Δ':ZMod r)≠0) (hdiff:(Δ':ZMod r)-(Δ:ZMod r)≠0) : (((((univ:Finset (ZMod r × ZMod r × ZMod r)).filter (fun y=>y.2.1^2-4*y.1*y.2.2=(Δ:ZMod r))).filter (fun y=>y.2.1^2-(Δ':ZMod r)=0)).card:ℕ):ℤ) =(1+jacobiSym Δ' r)*((r:ℤ)-1):=by
 have h2:(2:ZMod r)≠0:=by simpa using zmod_natCast_ne_zero_of_pos_lt (r:=r) (n:=2) (by omega) hr2
 have h4:(4:ZMod r)≠0:=by
   have:(4:ZMod r)=2*2:=by norm_num
   rw [this];exact mul_ne_zero h2 h2
 set V:=(univ:Finset (ZMod r × ZMod r × ZMod r)).filter
   (fun y=>y.2.1^2-4*y.1*y.2.2=(Δ:ZMod r))
 let Sq':=(univ:Finset (ZMod r)).filter (fun t=>t^2=(Δ':ZMod r))
 let NZ:=(univ:Finset (ZMod r)).filter (fun x=>x≠0)
 have hcard:(V.filter (fun y=>y.2.1^2-(Δ':ZMod r)=0)).card=Sq'.card*(r-1):=by
   have hT:(Sq' ×ˢ NZ).card=Sq'.card*(r-1):=by simp [NZ,card_product,card_ne_zero_zmod]
   rw [← hT]
   refine card_bij (fun y _=>(y.2.1,y.1)) ?_ ?_ ?_
   · intro y hy
     simp only [V,mem_filter,mem_univ,true_and] at hy
     have ht2:y.2.1^2=(Δ':ZMod r):=sub_eq_zero.mp hy.2
     have hw1:y.1≠0:=by
       intro h0;rw [h0,ht2] at hy
       exact hdiff (by linear_combination hy.1)
     simp [Sq',NZ,ht2,hw1]
   · intro y1 hy1 y2 hy2 heq
     simp only [V,mem_filter,mem_univ,true_and] at hy1 hy2;simp only [Prod.mk.injEq] at heq
     have ht2:y1.2.1^2=(Δ':ZMod r):=sub_eq_zero.mp hy1.2
     have hw1:y1.1≠0:=by
       intro h0;rw [h0,ht2] at hy1
       exact hdiff (by linear_combination hy1.1)
     have h4w:4*y1.1≠0:=mul_ne_zero h4 hw1
     have hw2:y1.2.2=y2.2.2:=by
       apply mul_left_cancel₀ h4w
       have h1:4*y1.1*y1.2.2=y1.2.1^2-(Δ:ZMod r):=by linear_combination -hy1.1
       have h2':4*y1.1*y2.2.2=y1.2.1^2-(Δ:ZMod r):=by rw [heq.1,heq.2];linear_combination -hy2.1
       exact h1.trans h2'.symm
     exact Prod.ext heq.2 (Prod.ext heq.1 hw2)
   · intro tw htw
     simp only [mem_product,Sq',NZ,mem_filter,mem_univ,true_and] at htw
     have h4w:4*tw.2≠0:=mul_ne_zero h4 htw.2
     refine ⟨(tw.2,tw.1,(tw.1^2-(Δ:ZMod r))*(4*tw.2)⁻¹),?_,rfl⟩
     simp only [V,mem_filter,mem_univ,true_and]
     refine ⟨?_,sub_eq_zero.mpr htw.1⟩
     have hmul:4*tw.2*((tw.1^2-(Δ:ZMod r))*(4*tw.2)⁻¹) =tw.1^2-(Δ:ZMod r):=by rw [mul_comm (4*tw.2),mul_assoc,inv_mul_cancel₀ h4w,mul_one]
     rw [hmul];ring
 have hSq':(Sq'.card:ℤ)=1+jacobiSym Δ' r:=card_sq_eq_zmod hr2 Δ' hΔ'
 have hr1:1≤r:=by omega
 rw [hcard];push_cast;rw [Nat.cast_sub hr1,hSq'];push_cast;ring
private lemma local_density_arith {r:ℝ} {χ χ':ℝ} (hr:100≤r) (hχ:χ=1∨χ=-1) (hχ':χ'=1∨χ'=-1) {g:ℝ} (hg:g=((6+2*χ+χ')*r-(5+χ+χ'))/(r*(r+χ))) :
   |g-(6+2*χ+χ')/r|≤25/r^2∧2/r≤g∧g≤10/r:=by
 have hr_pos:0<r:=by linarith
 have hr_ne:r≠0:=ne_of_gt hr_pos
 rcases hχ with rfl | rfl <;> rcases hχ' with rfl | rfl
 · have hden:0<r+1:=by linarith
   have hdiff:g-(6+2*1+1)/r=-16/(r*(r+1)):=by rw [hg];field_simp [hr_ne,ne_of_gt hden];ring
   refine ⟨?_,?_,?_⟩
   · rw [hdiff,abs_div,abs_neg,abs_of_pos (by norm_num:(0:ℝ)<16),abs_of_pos (mul_pos hr_pos hden)]
     rw [div_le_div_iff₀ (mul_pos hr_pos hden) (pow_pos hr_pos 2)];nlinarith
   · rw [hg,div_le_div_iff₀ hr_pos (mul_pos hr_pos hden)]
     nlinarith
   · rw [hg,div_le_div_iff₀ (mul_pos hr_pos hden) hr_pos]
     nlinarith
 · have hden:0<r+1:=by linarith
   have hdiff:g-(6+2*1+-1)/r=-12/(r*(r+1)):=by rw [hg];field_simp [hr_ne,ne_of_gt hden];ring
   refine ⟨?_,?_,?_⟩
   · rw [hdiff,abs_div,abs_neg,abs_of_pos (by norm_num:(0:ℝ)<12),abs_of_pos (mul_pos hr_pos hden)]
     rw [div_le_div_iff₀ (mul_pos hr_pos hden) (pow_pos hr_pos 2)];nlinarith
   · rw [hg,div_le_div_iff₀ hr_pos (mul_pos hr_pos hden)]
     nlinarith
   · rw [hg,div_le_div_iff₀ (mul_pos hr_pos hden) hr_pos]
     nlinarith
 · have hden:0<r+-1:=by linarith
   have hdiff:g-(6+2*-1+1)/r=0:=by rw [hg];field_simp [hr_ne,ne_of_gt hden];ring
   refine ⟨?_,?_,?_⟩
   · rw [hdiff,abs_zero]
     positivity
   · rw [hg,div_le_div_iff₀ hr_pos (mul_pos hr_pos hden)]
     nlinarith
   · rw [hg,div_le_div_iff₀ (mul_pos hr_pos hden) hr_pos]
     nlinarith
 · have hden:0<r+-1:=by linarith
   have hdiff:g-(6+2*-1+-1)/r=0:=by rw [hg];field_simp [hr_ne,ne_of_gt hden];ring
   refine ⟨?_,?_,?_⟩
   · rw [hdiff,abs_zero]
     positivity
   · rw [hg,div_le_div_iff₀ hr_pos (mul_pos hr_pos hden)]
     nlinarith
   · rw [hg,div_le_div_iff₀ (mul_pos hr_pos hden) hr_pos]
     nlinarith
private def badTriple (p:ℕ) (σ:ℤ) (r:ℕ) (y:ZMod r × ZMod r × ZMod r):Prop :=y.1=0∨y.2.2=0∨y.2.1+(p:ZMod r)=0 ∨((p:ZMod r)+1)*y.2.1-(p:ZMod r)^2+(p:ZMod r)=0 ∨((p:ZMod r)-1)*y.2.1-(p:ZMod r)^2-(p:ZMod r)=0 ∨y.2.1^2-(((p:ℤ)^2+4*σ:ℤ):ZMod r)=0
private instance instDecidablePredBadTriple (p:ℕ) (σ:ℤ) (r:ℕ) : DecidablePred (badTriple p σ r):=by
 intro y
 unfold badTriple
 infer_instance
theorem local_density_bound (p:ℕ) (hp:p.Prime) (hp300:300<p) (σ:ℤ) (hσ:σ=(p:ℤ)∨σ=-(p:ℤ)) (A B C:ℤ) (hA:A≠0) (hdisc:B^2-4*A*C=(p:ℤ)^2-4*σ) (r:ℕ) [Fact r.Prime] (hr:10*p^2<r) (hrA:¬ ((r:ℤ)∣A)) :
   let Ω:=(SL2 r).filter (badMod p σ A B C r)
   let g:=(Ω.card:ℝ)/((SL2 r).card:ℝ)
   |g-(6+2*(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ) +(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ))/(r:ℝ)|≤25/(r:ℝ)^2 ∧
   2/(r:ℝ)≤g∧g≤10/(r:ℝ):=by
 let _:=hp
 let _:=hA
 intro Ω g
 have hpZ:(300:ℤ)<(p:ℤ):=by exact_mod_cast hp300
 have hrZ:10*(p:ℤ)^2<(r:ℤ):=by exact_mod_cast hr
 have hr2:2<r:=by nlinarith only [hp300,hr]
 have hr100:(100:ℝ)≤(r:ℝ):=by
   have:100≤r:=by nlinarith only [hp300,hr]
   exact_mod_cast this
 let Δ:ℤ:=(p:ℤ)^2-4*σ
 let Δ':ℤ:=(p:ℤ)^2+4*σ
 have hΔ_nz:(Δ:ZMod r)≠0:=by
   apply zmod_intCast_ne_zero_of_pos_lt
   · rcases hσ with rfl | rfl <;> nlinarith only [hpZ]
   · rcases hσ with rfl | rfl <;> nlinarith only [hpZ,hrZ]
 have hΔ'_nz:(Δ':ZMod r)≠0:=by
   apply zmod_intCast_ne_zero_of_pos_lt
   · rcases hσ with rfl | rfl <;> nlinarith only [hpZ]
   · rcases hσ with rfl | rfl <;> nlinarith only [hpZ,hrZ]
 have hA_nz:(A:ZMod r)≠0:=by
   intro h0;exact hrA ((ZMod.intCast_zmod_eq_zero_iff_dvd A r).mp h0)
 have hdiscZ:(B:ZMod r)^2-4*(A:ZMod r)*(C:ZMod r)=(Δ:ZMod r):=by
   have:=congrArg (Int.cast (R:=ZMod r)) hdisc
   simpa [Δ] using this
 have hp_nz:(p:ZMod r)≠0 :=zmod_natCast_ne_zero_of_pos_lt (by omega) (by nlinarith only [hp300,hr])
 have h2_nz:(2:ZMod r)≠0:=by simpa using zmod_natCast_ne_zero_of_pos_lt (r:=r) (n:=2) (by omega) hr2
 have h4_nz:(4:ZMod r)≠0:=by
   have:(4:ZMod r)=2*2:=by norm_num
   rw [this];exact mul_ne_zero h2_nz h2_nz
 have h8_nz:(8:ZMod r)≠0:=by
   have:(8:ZMod r)=2*4:=by norm_num
   rw [this];exact mul_ne_zero h2_nz h4_nz
 have hpp1_nz:((p:ZMod r)+1)≠0:=by
   have:((p:ZMod r)+1)=((p+1:ℕ):ZMod r):=by push_cast;rfl
   rw [this]
   exact zmod_natCast_ne_zero_of_pos_lt (by omega) (by nlinarith only [hp300,hr])
 have hpm1_nz:((p:ZMod r)-1)≠0:=by
   have:((p:ZMod r)-1)=(((p:ℤ)-1:ℤ):ZMod r):=by push_cast;rfl
   rw [this]
   exact zmod_intCast_ne_zero_of_pos_lt (by omega) (by nlinarith only [hpZ,hrZ])
 have hσ_nz:(σ:ZMod r)≠0:=by
   rcases hσ with rfl | rfl
   · simpa using hp_nz
   · simpa using neg_ne_zero.mpr hp_nz
 have h4σ_nz:4*(σ:ZMod r)≠0:=mul_ne_zero h4_nz hσ_nz
 have h8σ_nz:8*(σ:ZMod r)≠0:=mul_ne_zero h8_nz hσ_nz
 have hΔdiff_nz:(Δ':ZMod r)-(Δ:ZMod r)≠0:=by
   have:(Δ':ZMod r)-(Δ:ZMod r)=8*(σ:ZMod r):=by simp only [Δ,Δ'];push_cast;ring
   rw [this];exact h8σ_nz
 have hres_pos1:((2*(p:ℤ)+1:ℤ):ZMod r)≠0 :=zmod_intCast_ne_zero_of_pos_lt (by nlinarith only [hpZ]) (by nlinarith only [hpZ,hrZ])
 have hres_pos2:((2*(p:ℤ)-1:ℤ):ZMod r)≠0 :=zmod_intCast_ne_zero_of_pos_lt (by nlinarith only [hpZ]) (by nlinarith only [hpZ,hrZ])
 have hres_pos3:((2*(p:ℤ)^2+2*(p:ℤ)+1:ℤ):ZMod r)≠0 :=zmod_intCast_ne_zero_of_pos_lt (by nlinarith only [hpZ]) (by nlinarith only [hpZ,hrZ])
 have hres_pos4:((2*(p:ℤ)^2-2*(p:ℤ)+1:ℤ):ZMod r)≠0 :=zmod_intCast_ne_zero_of_pos_lt (by nlinarith only [hpZ]) (by nlinarith only [hpZ,hrZ])
 let V:=(univ:Finset (ZMod r × ZMod r × ZMod r)).filter
   (fun y=>y.2.1^2-4*y.1*y.2.2=(Δ:ZMod r))
 let S:=V.filter (badTriple p σ r)
 have hΩ_eq:Ω=(SL2 r).filter
     (fun g=>badTriple p σ r (formActZ ((A:ZMod r),(B:ZMod r),(C:ZMod r)) g)):=by
   ext x
   rw [mem_filter,mem_filter];rfl
 have hg_ratio:g=(S.card:ℝ)/(V.card:ℝ):=by
   dsimp only [g];rw [hΩ_eq];exact ratio_eq_variety_ratio hr2 hΔ_nz hA_nz hdiscZ (badTriple p σ r)
 let t3:ZMod r:=-(p:ZMod r)
 let t4:ZMod r:=((p:ZMod r)^2-(p:ZMod r))*((p:ZMod r)+1)⁻¹
 let t5:ZMod r:=((p:ZMod r)^2+(p:ZMod r))*((p:ZMod r)-1)⁻¹
 have ht4_eq:((p:ZMod r)+1)*t4=(p:ZMod r)^2-(p:ZMod r):=by simp only [t4];rw [mul_comm ((p:ZMod r)+1),mul_assoc,inv_mul_cancel₀ hpp1_nz,mul_one]
 have ht5_eq:((p:ZMod r)-1)*t5=(p:ZMod r)^2+(p:ZMod r):=by simp only [t5];rw [mul_comm ((p:ZMod r)-1),mul_assoc,inv_mul_cancel₀ hpm1_nz,mul_one]
 have ht3_disc:t3^2-(Δ:ZMod r)≠0:=by
   have:t3^2-(Δ:ZMod r)=4*(σ:ZMod r):=by simp only [t3,Δ];push_cast;ring
   rw [this];exact h4σ_nz
 have ht4_disc:t4^2-(Δ:ZMod r)≠0:=by
   intro h0
   have hmul:((p:ZMod r)+1)^2*(t4^2-(Δ:ZMod r))=0:=by rw [h0,mul_zero]
   have hexp:((p:ZMod r)^2-(p:ZMod r))^2-((p:ZMod r)+1)^2*(Δ:ZMod r)=0:=by
     calc ((p:ZMod r)^2-(p:ZMod r))^2-((p:ZMod r)+1)^2*(Δ:ZMod r)
         = (((p:ZMod r)+1)*t4)^2-((p:ZMod r)+1)^2*(Δ:ZMod r):=by rw [ht4_eq]
       _=((p:ZMod r)+1)^2*(t4^2-(Δ:ZMod r)):=by ring
       _=0:=hmul
   rcases hσ with rfl | rfl
   · have hfac:(4:ZMod r)*(p:ZMod r)*((2*(p:ℤ)+1:ℤ):ZMod r)=0:=by
       simp only [Δ] at hexp;push_cast at hexp ⊢;linear_combination hexp
     exact mul_ne_zero (mul_ne_zero h4_nz hp_nz) hres_pos1 hfac
   · have hfac:(4:ZMod r)*(p:ZMod r)*((2*(p:ℤ)^2+2*(p:ℤ)+1:ℤ):ZMod r)=0:=by
       simp only [Δ] at hexp;push_cast at hexp ⊢;linear_combination -hexp
     exact mul_ne_zero (mul_ne_zero h4_nz hp_nz) hres_pos3 hfac
 have ht5_disc:t5^2-(Δ:ZMod r)≠0:=by
   intro h0
   have hmul:((p:ZMod r)-1)^2*(t5^2-(Δ:ZMod r))=0:=by rw [h0,mul_zero]
   have hexp:((p:ZMod r)^2+(p:ZMod r))^2-((p:ZMod r)-1)^2*(Δ:ZMod r)=0:=by
     calc ((p:ZMod r)^2+(p:ZMod r))^2-((p:ZMod r)-1)^2*(Δ:ZMod r)
         = (((p:ZMod r)-1)*t5)^2-((p:ZMod r)-1)^2*(Δ:ZMod r):=by rw [ht5_eq]
       _=((p:ZMod r)-1)^2*(t5^2-(Δ:ZMod r)):=by ring
       _=0:=hmul
   rcases hσ with rfl | rfl
   · have hfac:(4:ZMod r)*(p:ZMod r)*((2*(p:ℤ)^2-2*(p:ℤ)+1:ℤ):ZMod r)=0:=by
       simp only [Δ] at hexp;push_cast at hexp ⊢;linear_combination hexp
     exact mul_ne_zero (mul_ne_zero h4_nz hp_nz) hres_pos4 hfac
   · have hfac:(4:ZMod r)*(p:ZMod r)*((2*(p:ℤ)-1:ℤ):ZMod r)=0:=by
       simp only [Δ] at hexp;push_cast at hexp ⊢;linear_combination hexp
     exact mul_ne_zero (mul_ne_zero h4_nz hp_nz) hres_pos2 hfac
 have ht34:t3≠t4:=by
   intro h
   have hmul:((p:ZMod r)+1)*t3=(p:ZMod r)^2-(p:ZMod r):=by rw [h,ht4_eq]
   have h2p2:(2:ZMod r)*(p:ZMod r)*(p:ZMod r)=0:=by simp only [t3] at hmul;linear_combination -hmul
   exact mul_ne_zero (mul_ne_zero h2_nz hp_nz) hp_nz h2p2
 have ht35:t3≠t5:=by
   intro h
   have hmul:((p:ZMod r)-1)*t3=(p:ZMod r)^2+(p:ZMod r):=by rw [h,ht5_eq]
   have h2p2:(2:ZMod r)*(p:ZMod r)*(p:ZMod r)=0:=by simp only [t3] at hmul;linear_combination -hmul
   exact mul_ne_zero (mul_ne_zero h2_nz hp_nz) hp_nz h2p2
 have ht45:t4≠t5:=by
   intro h
   have hmul:((p:ZMod r)-1)*(((p:ZMod r)+1)*t4) =((p:ZMod r)+1)*(((p:ZMod r)-1)*t5):=by rw [h];ring
   rw [ht4_eq,ht5_eq] at hmul
   have h4p2:(4:ZMod r)*(p:ZMod r)*(p:ZMod r)=0:=by linear_combination -hmul
   exact mul_ne_zero (mul_ne_zero h4_nz hp_nz) hp_nz h4p2
 have ht3_sq:t3^2-(Δ':ZMod r)≠0:=by
   have:t3^2-(Δ':ZMod r)=-(4*(σ:ZMod r)):=by simp only [t3,Δ'];push_cast;ring
   rw [this];exact neg_ne_zero.mpr h4σ_nz
 have ht4_sq:t4^2-(Δ':ZMod r)≠0:=by
   intro h0
   have hmul:((p:ZMod r)+1)^2*(t4^2-(Δ':ZMod r))=0:=by rw [h0,mul_zero]
   have hexp:((p:ZMod r)^2-(p:ZMod r))^2-((p:ZMod r)+1)^2*(Δ':ZMod r)=0:=by
     calc ((p:ZMod r)^2-(p:ZMod r))^2-((p:ZMod r)+1)^2*(Δ':ZMod r)
         = (((p:ZMod r)+1)*t4)^2-((p:ZMod r)+1)^2*(Δ':ZMod r):=by rw [ht4_eq]
       _=((p:ZMod r)+1)^2*(t4^2-(Δ':ZMod r)):=by ring
       _=0:=hmul
   rcases hσ with rfl | rfl
   · have hfac:(4:ZMod r)*(p:ZMod r)*((2*(p:ℤ)^2+2*(p:ℤ)+1:ℤ):ZMod r)=0:=by
       simp only [Δ'] at hexp;push_cast at hexp ⊢;linear_combination -hexp
     exact mul_ne_zero (mul_ne_zero h4_nz hp_nz) hres_pos3 hfac
   · have hfac:(4:ZMod r)*(p:ZMod r)*((2*(p:ℤ)+1:ℤ):ZMod r)=0:=by
       simp only [Δ'] at hexp;push_cast at hexp ⊢;linear_combination hexp
     exact mul_ne_zero (mul_ne_zero h4_nz hp_nz) hres_pos1 hfac
 have ht5_sq:t5^2-(Δ':ZMod r)≠0:=by
   intro h0
   have hmul:((p:ZMod r)-1)^2*(t5^2-(Δ':ZMod r))=0:=by rw [h0,mul_zero]
   have hexp:((p:ZMod r)^2+(p:ZMod r))^2-((p:ZMod r)-1)^2*(Δ':ZMod r)=0:=by
     calc ((p:ZMod r)^2+(p:ZMod r))^2-((p:ZMod r)-1)^2*(Δ':ZMod r)
         = (((p:ZMod r)-1)*t5)^2-((p:ZMod r)-1)^2*(Δ':ZMod r):=by rw [ht5_eq]
       _=((p:ZMod r)-1)^2*(t5^2-(Δ':ZMod r)):=by ring
       _=0:=hmul
   rcases hσ with rfl | rfl
   · have hfac:(4:ZMod r)*(p:ZMod r)*((2*(p:ℤ)-1:ℤ):ZMod r)=0:=by
       simp only [Δ'] at hexp;push_cast at hexp ⊢;linear_combination hexp
     exact mul_ne_zero (mul_ne_zero h4_nz hp_nz) hres_pos2 hfac
   · have hfac:(4:ZMod r)*(p:ZMod r)*((2*(p:ℤ)^2-2*(p:ℤ)+1:ℤ):ZMod r)=0:=by
       simp only [Δ'] at hexp;push_cast at hexp ⊢;linear_combination hexp
     exact mul_ne_zero (mul_ne_zero h4_nz hp_nz) hres_pos4 hfac
 let E12:=V.filter (fun y=>y.1=0∨y.2.2=0)
 let E3:=V.filter (fun y=>y.2.1=t3)
 let E4:=V.filter (fun y=>y.2.1=t4)
 let E5:=V.filter (fun y=>y.2.1=t5)
 let E6:=V.filter (fun y=>y.2.1^2-(Δ':ZMod r)=0)
 have hS_eq:S=E12∪E3∪E4∪E5∪E6:=by
   ext y
   simp only [S,E12,E3,E4,E5,E6,badTriple,Finset.mem_union,mem_filter]
   have hc3:y.2.1+(p:ZMod r)=0↔y.2.1=t3:=by
     constructor
     · intro h;simp only [t3];linear_combination h
     · intro h;rw [h];simp [t3]
   have hc4:((p:ZMod r)+1)*y.2.1-(p:ZMod r)^2+(p:ZMod r)=0↔y.2.1=t4:=by
     constructor
     · intro h
       apply mul_left_cancel₀ hpp1_nz
       rw [ht4_eq];linear_combination h
     · intro h
       rw [h];linear_combination ht4_eq
   have hc5:((p:ZMod r)-1)*y.2.1-(p:ZMod r)^2-(p:ZMod r)=0↔y.2.1=t5:=by
     constructor
     · intro h
       apply mul_left_cancel₀ hpm1_nz
       rw [ht5_eq];linear_combination h
     · intro h
       rw [h];linear_combination ht5_eq
   rw [hc3,hc4,hc5]
   constructor
   · rintro ⟨hyV,h1 | h2 | h3 | h4 | h5 | h6⟩
     · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hyV,Or.inl h1⟩)))
     · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hyV,Or.inr h2⟩)))
     · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hyV,h3⟩)))
     · exact Or.inl (Or.inl (Or.inr ⟨hyV,h4⟩))
     · exact Or.inl (Or.inr ⟨hyV,h5⟩)
     · exact Or.inr ⟨hyV,h6⟩
   · rintro ((((⟨hyV,h1 | h2⟩ | ⟨hyV,h3⟩) | ⟨hyV,h4⟩) | ⟨hyV,h5⟩) | ⟨hyV,h6⟩)
     · exact ⟨hyV,Or.inl h1⟩
     · exact ⟨hyV,Or.inr (Or.inl h2)⟩
     · exact ⟨hyV,Or.inr (Or.inr (Or.inl h3))⟩
     · exact ⟨hyV,Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
     · exact ⟨hyV,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))⟩
     · exact ⟨hyV,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))⟩
 have hdisj_12_t:∀ {t0:ZMod r},t0^2-(Δ:ZMod r)≠0 → Disjoint E12 (V.filter (fun y=>y.2.1=t0)):=by
   intro t0 ht0;rw [disjoint_left]
   intro y hy1 hy2;simp only [E12,V,mem_filter,mem_univ,true_and] at hy1 hy2
   rcases hy1.2 with hw1 | hw2
   · rw [hw1,hy2.2] at hy1
     exact ht0 (by linear_combination hy1.1)
   · rw [hw2,hy2.2] at hy1
     exact ht0 (by linear_combination hy1.1)
 have hdisj_12_6:Disjoint E12 E6:=by
   rw [disjoint_left]
   intro y hy1 hy2;simp only [E12,E6,V,mem_filter,mem_univ,true_and] at hy1 hy2
   rcases hy1.2 with hw1 | hw2
   · rw [hw1] at hy1
     exact hΔdiff_nz (by linear_combination hy1.1-hy2.2)
   · rw [hw2] at hy1
     exact hΔdiff_nz (by linear_combination hy1.1-hy2.2)
 have hdisj_34:Disjoint E3 E4:=by
   rw [disjoint_left];intro y hy1 hy2;simp only [E3,E4,mem_filter] at hy1 hy2;exact ht34 (hy1.2.symm.trans hy2.2)
 have hdisj_35:Disjoint E3 E5:=by
   rw [disjoint_left];intro y hy1 hy2;simp only [E3,E5,mem_filter] at hy1 hy2;exact ht35 (hy1.2.symm.trans hy2.2)
 have hdisj_45:Disjoint E4 E5:=by
   rw [disjoint_left];intro y hy1 hy2;simp only [E4,E5,mem_filter] at hy1 hy2;exact ht45 (hy1.2.symm.trans hy2.2)
 have hdisj_36:Disjoint E3 E6:=by
   rw [disjoint_left];intro y hy1 hy2;simp only [E3,E6,mem_filter] at hy1 hy2;rw [hy1.2] at hy2;exact ht3_sq hy2.2
 have hdisj_46:Disjoint E4 E6:=by
   rw [disjoint_left];intro y hy1 hy2;simp only [E4,E6,mem_filter] at hy1 hy2;rw [hy1.2] at hy2;exact ht4_sq hy2.2
 have hdisj_56:Disjoint E5 E6:=by
   rw [disjoint_left];intro y hy1 hy2;simp only [E5,E6,mem_filter] at hy1 hy2;rw [hy1.2] at hy2;exact ht5_sq hy2.2
 have hS_card:S.card=E12.card+E3.card+E4.card+E5.card+E6.card:=by
   rw [hS_eq];rw [card_union_of_disjoint,card_union_of_disjoint,card_union_of_disjoint,card_union_of_disjoint]
   · exact hdisj_12_t ht3_disc
   · exact disjoint_union_left.mpr ⟨hdisj_12_t ht4_disc,hdisj_34⟩
   · exact disjoint_union_left.mpr
       ⟨disjoint_union_left.mpr ⟨hdisj_12_t ht5_disc,hdisj_35⟩,hdisj_45⟩
   · exact disjoint_union_left.mpr
       ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_12_6,hdisj_36⟩,hdisj_46⟩,hdisj_56⟩
 have hE12_c:(E12.card:ℤ)=(2*(r:ℤ)-1)*(1+jacobiSym Δ r) :=card_variety_w1_or_w2_zero hr2 Δ hΔ_nz
 have hE3_c:E3.card=r-1:=card_variety_fixed_t hr2 ht3_disc
 have hE4_c:E4.card=r-1:=card_variety_fixed_t hr2 ht4_disc
 have hE5_c:E5.card=r-1:=card_variety_fixed_t hr2 ht5_disc
 have hE6_c:(E6.card:ℤ)=(1+jacobiSym Δ' r)*((r:ℤ)-1) :=card_variety_t_sq_eq hr2 Δ Δ' hΔ'_nz hΔdiff_nz
 have hV_c:(V.card:ℤ)=(r:ℤ)*((r:ℤ)+jacobiSym Δ r) :=card_variety_zmod hr2 Δ hΔ_nz
 have hr1:1≤r:=by omega
 have hS_Z:(S.card:ℤ) =(6+2*jacobiSym Δ r+jacobiSym Δ' r)*(r:ℤ) - (5+jacobiSym Δ r+jacobiSym Δ' r):=by
   have hZ:(S.card:ℤ) =(E12.card:ℤ)+(E3.card:ℤ)+(E4.card:ℤ)+(E5.card:ℤ)+(E6.card:ℤ):=by
     exact_mod_cast hS_card
   rw [hZ,hE12_c,hE3_c,hE4_c,hE5_c,hE6_c,Nat.cast_sub hr1];push_cast;ring
 have hg_formula:g =((6+2*(jacobiSym Δ r:ℝ)+(jacobiSym Δ' r:ℝ))*(r:ℝ) - (5+(jacobiSym Δ r:ℝ)+(jacobiSym Δ' r:ℝ))) /((r:ℝ)*((r:ℝ)+(jacobiSym Δ r:ℝ))):=by
   rw [hg_ratio]
   have hSR:(S.card:ℝ) =(6+2*(jacobiSym Δ r:ℝ)+(jacobiSym Δ' r:ℝ))*(r:ℝ) - (5+(jacobiSym Δ r:ℝ)+(jacobiSym Δ' r:ℝ)):=by
     exact_mod_cast hS_Z
   have hVR:(V.card:ℝ)=(r:ℝ)*((r:ℝ)+(jacobiSym Δ r:ℝ)):=by
     exact_mod_cast hV_c
   rw [hSR,hVR]
 have hχ:(jacobiSym Δ r:ℝ)=1∨(jacobiSym Δ r:ℝ)=-1:=by
   rcases jacobiSym_eq_one_or_neg_one (r:=r) Δ hΔ_nz with h | h <;> [left;right] <;>
     exact_mod_cast h
 have hχ':(jacobiSym Δ' r:ℝ)=1∨(jacobiSym Δ' r:ℝ)=-1:=by
   rcases jacobiSym_eq_one_or_neg_one (r:=r) Δ' hΔ'_nz with h | h <;> [left;right] <;>
     exact_mod_cast h
 exact local_density_arith hr100 hχ hχ' hg_formula
end DensityHelper
namespace KloostermanHelper
noncomputable def eUnit (q:ℕ) (x:ℤ):ℂ :=Complex.exp (2*pi*Complex.I*(x:ℂ)/(q:ℂ))
noncomputable def kloosterman (q:ℕ) [NeZero q] (u v:ℤ):ℂ :=∑ x:(ZMod q)ˣ,eUnit q (u*((x:ZMod q).val:ℤ)+v*(((x⁻¹:(ZMod q)ˣ):ZMod q).val:ℤ))
noncomputable def ramanujan (q:ℕ) [NeZero q] (u:ℤ):ℂ :=∑ x:(ZMod q)ˣ,eUnit q (u*((x:ZMod q).val:ℤ))
lemma kloosterman_eq_sum (q:ℕ) [NeZero q] (u v:ℤ) : kloosterman q u v =∑ x:(ZMod q)ˣ,eUnit q (u*((x:ZMod q).val:ℤ)+v*(((x⁻¹:(ZMod q)ˣ):ZMod q).val:ℤ)) :=
 rfl
lemma ramanujan_eq_sum (q:ℕ) [NeZero q] (u:ℤ) : ramanujan q u=∑ x:(ZMod q)ˣ,eUnit q (u*((x:ZMod q).val:ℤ)) :=
 rfl
lemma kloosterman_congr_mod {q1 q2:ℕ} [NeZero q1] [NeZero q2] (h:q1=q2) (u v:ℤ) : kloosterman q1 u v=kloosterman q2 u v:=by
 subst h;rfl
lemma ramanujan_eq_kloosterman_zero (q:ℕ) [NeZero q] (u:ℤ) : ramanujan q u=kloosterman q u 0:=by
 unfold ramanujan kloosterman;simp
lemma eUnit_zero (q:ℕ):eUnit q 0=1:=by simp [eUnit]
lemma eUnit_add (q:ℕ) (x y:ℤ):eUnit q (x+y)=eUnit q x*eUnit q y:=by
 simp only [eUnit,← Complex.exp_add]
 congr 1
 push_cast;ring
lemma eUnit_neg (q:ℕ) (x:ℤ):eUnit q (-x)=(eUnit q x)⁻¹:=by
 simp only [eUnit,← Complex.exp_neg]
 congr 1
 push_cast;ring
lemma eUnit_sub (q:ℕ) (x y:ℤ):eUnit q (x-y)=eUnit q x*(eUnit q y)⁻¹:=by rw [sub_eq_add_neg,eUnit_add,eUnit_neg]
lemma eUnit_mul_nat (q:ℕ) (x:ℤ) (n:ℕ):eUnit q ((n:ℤ)*x)=(eUnit q x)^n:=by
 induction n with
 | zero=>simp [eUnit_zero]
 | succ n ih =>
   push_cast;rw [add_mul,one_mul,eUnit_add,ih,pow_succ]
lemma norm_eUnit (q:ℕ) (x:ℤ):‖eUnit q x‖=1:=by
 unfold eUnit
 have h:2*(pi:ℂ)*Complex.I*(x:ℂ)/(q:ℂ) =(((2*pi*(x:ℝ)/(q:ℝ)):ℝ):ℂ)*Complex.I:=by
   push_cast;ring
 rw [h,Complex.norm_exp_ofReal_mul_I]
lemma star_eUnit (q:ℕ) (x:ℤ):starRingEnd ℂ (eUnit q x)=eUnit q (-x):=by
 unfold eUnit;rw [← Complex.exp_conj]
 congr 1
 simp only [map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast,map_natCast];push_cast;ring
lemma eUnit_eq_one_iff {q:ℕ} (hq:0<q) (x:ℤ):eUnit q x=1↔(q:ℤ)∣x:=by
 unfold eUnit;rw [Complex.exp_eq_one_iff]
 have hqC:(q:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
 have hpi:(2*(pi:ℂ)*Complex.I)≠0:=by simp [pi_ne_zero,Complex.I_ne_zero]
 constructor
 · rintro ⟨n,hn⟩
   refine ⟨n,?_⟩
   have h1:(x:ℂ)=(n:ℂ)*(q:ℂ):=by
     have h2:2*(pi:ℂ)*Complex.I*(x:ℂ) =(n:ℂ)*(2*(pi:ℂ)*Complex.I)*(q:ℂ):=by exact (div_eq_iff hqC).mp hn
     have h3:(2*(pi:ℂ)*Complex.I)*(x:ℂ) =(2*(pi:ℂ)*Complex.I)*((n:ℂ)*(q:ℂ)):=by linear_combination h2
     exact mul_left_cancel₀ hpi h3
   have h4:(x:ℂ)=((q:ℤ)*n:ℤ):=by
     push_cast;linear_combination h1
   exact Int.cast_injective h4
 · rintro ⟨n,rfl⟩
   refine ⟨n,?_⟩
   push_cast;field_simp [hqC]
lemma eUnit_eq_of_modeq {q:ℕ} (hq:0<q) {x y:ℤ} (h:(q:ℤ)∣(x-y)) : eUnit q x=eUnit q y:=by
 have h1:eUnit q (x-y)=1:=(eUnit_eq_one_iff hq (x-y)).mpr h
 rw [eUnit_sub] at h1;exact eq_of_mul_inv_eq_one h1
lemma eUnit_eq_of_zmod_eq {q:ℕ} (hq:0<q) {x y:ℤ} (h:(x:ZMod q)=(y:ZMod q)) : eUnit q x=eUnit q y:=by
 apply eUnit_eq_of_modeq hq
 rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];push_cast;exact sub_eq_zero.mpr h
lemma eUnit_mul_cancel {d q:ℕ} (hd:0<d) (x:ℤ) : eUnit (d*q) ((d:ℤ)*x)=eUnit q x:=by
 unfold eUnit
 congr 1
 have hdC:(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
 push_cast;field_simp [hdC]
lemma eUnit_zmod_val {q:ℕ} (hq:0<q) (x:ℤ) : eUnit q (((x:ZMod q).val:ℕ):ℤ)=eUnit q x:=by
 have:NeZero q:=⟨Nat.ne_of_gt hq⟩
 apply eUnit_eq_of_zmod_eq hq
 simp
lemma sum_eUnit_zmod {q:ℕ} [NeZero q] (u:ℤ) : ∑ x:ZMod q,eUnit q (u*(x.val:ℤ))=if (q:ℤ)∣u then (q:ℂ) else 0:=by
 have hq:0<q:=Nat.pos_of_ne_zero (NeZero.ne q)
 split_ifs with h
 · have hterm:∀ x:ZMod q,eUnit q (u*(x.val:ℤ))=1:=fun x =>
     (eUnit_eq_one_iff hq _).mpr (dvd_mul_of_dvd_left h _)
   simp_rw [hterm];simp [ZMod.card]
 · set S:=∑ x:ZMod q,eUnit q (u*(x.val:ℤ))
   have hzeta:eUnit q u≠1:=fun h1=>h ((eUnit_eq_one_iff hq u).mp h1)
   have hshift:eUnit q u*S=S:=by
     rw [mul_sum]
     have h1:∀ x:ZMod q,eUnit q u*eUnit q (u*(x.val:ℤ)) =eUnit q (u*((x+1).val:ℤ)):=by
       intro x;rw [← eUnit_add]
       apply eUnit_eq_of_zmod_eq hq
       simp;ring
     simp_rw [h1];exact Equiv.sum_comp (Equiv.addRight (1:ZMod q)) (fun x:ZMod q=>eUnit q (u*(x.val:ℤ)))
   have h0:(eUnit q u-1)*S=0:=by linear_combination hshift
   exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hzeta)
lemma nat_add_one_le_two_pow (k:ℕ):k+1≤2^k:=by
 induction k with
 | zero=>simp
 | succ k ih =>
   rw [pow_succ];omega
theorem divisors_card_le_rpow : ∃ C:ℝ,0<C∧∀ q:ℕ,0<q→(q.divisors.card:ℝ)≤C*(q:ℝ)^((1:ℝ)/32):=by
 set M:ℝ:=max 1 (32/log 2)
 set N:ℕ:=2^32
 have hlog2:0<log 2:=log_pos (by norm_num)
 have hM1:1≤M:=le_max_left _ _
 have hMpos:0<M:=lt_of_lt_of_le zero_lt_one hM1
 have hMlog:32/log 2≤M:=le_max_right _ _
 refine ⟨M^N,pow_pos hMpos N,?_⟩
 intro q hq
 have hq0:q≠0:=Nat.ne_of_gt hq
 have hcard:(q.divisors.card:ℝ) =∏ p∈q.primeFactors,((q.factorization p+1:ℕ):ℝ):=by
   rw [Nat.card_divisors hq0];simp
 have hqprod:(q:ℝ)=∏ p∈q.primeFactors,((p:ℝ)^(q.factorization p)):=by
   conv_lhs=>rw [← Nat.prod_factorization_pow_eq_self hq0]
   simp [Finsupp.prod]
 have hrpow:(q:ℝ)^((1:ℝ)/32) =∏ p∈q.primeFactors,((p:ℝ)^(q.factorization p))^((1:ℝ)/32):=by
   rw [hqprod,Real.finsetProd_rpow]
   intro p _;exact pow_nonneg (Nat.cast_nonneg p) _
 have hfactor:∀ p∈q.primeFactors,((q.factorization p+1:ℕ):ℝ) ≤ (if p<N then M else 1)*((p:ℝ)^(q.factorization p))^((1:ℝ)/32):=by
   intro p hp
   have hp_prime:p.Prime:=Nat.prime_of_mem_primeFactors hp
   have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp_prime.two_le
   have hp0:(0:ℝ)≤(p:ℝ):=by positivity
   set k:=q.factorization p
   have hpow_eq:((p:ℝ)^k)^((1:ℝ)/32)=((p:ℝ)^((1:ℝ)/32))^k:=by rw [← rpow_natCast (p:ℝ) k,← rpow_mul hp0,mul_comm,rpow_mul hp0,rpow_natCast]
   split_ifs with hlt
   · have h2le:((2:ℝ)^((1:ℝ)/32))^k≤((p:ℝ)^((1:ℝ)/32))^k:=by
       gcongr
     have hexp:(1:ℝ)+(k:ℝ)*(log 2/32)≤((2:ℝ)^((1:ℝ)/32))^k:=by
       have h2pow:((2:ℝ)^((1:ℝ)/32))^k =Real.exp ((k:ℝ)*(log 2/32)):=by
         rw [← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2),Real.rpow_def_of_pos (by norm_num:(0:ℝ)<2)]
         congr 1
         ring
       rw [h2pow];linarith [add_one_le_exp ((k:ℝ)*(log 2/32))]
     have hMmul:((k+1:ℕ):ℝ)≤M*(1+(k:ℝ)*(log 2/32)):=by
       have hM2:1≤M*(log 2/32):=by
         have h1:(32/log 2)*(log 2/32)≤M*(log 2/32) :=mul_le_mul_of_nonneg_right hMlog (by positivity)
         have h2:(32/log 2)*(log 2/32)=1:=by field_simp [hlog2.ne']
         linarith
       have h3:(k:ℝ)*1≤(k:ℝ)*(M*(log 2/32)) :=mul_le_mul_of_nonneg_left hM2 (Nat.cast_nonneg k)
       push_cast;nlinarith
     rw [hpow_eq]
     calc ((k+1:ℕ):ℝ)
         ≤ M*(1+(k:ℝ)*(log 2/32)):=hMmul
       _≤M*((2:ℝ)^((1:ℝ)/32))^k :=mul_le_mul_of_nonneg_left hexp hMpos.le
       _≤M*((p:ℝ)^((1:ℝ)/32))^k :=mul_le_mul_of_nonneg_left h2le hMpos.le
   · rw [one_mul,hpow_eq]
     have hNle:(N:ℝ)≤(p:ℝ):=by
       exact_mod_cast Nat.le_of_not_lt hlt
     have h2le:(2:ℝ)≤(p:ℝ)^((1:ℝ)/32):=by
       have hN2:(2:ℝ)=(N:ℝ)^((1:ℝ)/32):=by
         have hNval:(N:ℝ)=(2:ℝ)^(32:ℕ):=by
           norm_cast
         rw [hNval,← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2)]
         norm_num
       rw [hN2]
       exact rpow_le_rpow (Nat.cast_nonneg N) hNle (by norm_num)
     calc ((k+1:ℕ):ℝ)
         ≤ ((2^k:ℕ):ℝ):=by exact_mod_cast nat_add_one_le_two_pow k
       _=(2:ℝ)^k:=by push_cast;rfl
       _≤((p:ℝ)^((1:ℝ)/32))^k:=pow_le_pow_left₀ (by norm_num) h2le k
 rw [hcard,hrpow]
 calc ∏ p∈q.primeFactors,((q.factorization p+1:ℕ):ℝ)
     ≤ ∏ p∈q.primeFactors,((if p<N then M else 1)*((p:ℝ)^(q.factorization p))^((1:ℝ)/32)):=by
       apply prod_le_prod
       · intro p _
         exact Nat.cast_nonneg _
       · exact hfactor
   _=(∏ p∈q.primeFactors,(if p<N then M else 1)) *(∏ p∈q.primeFactors,((p:ℝ)^(q.factorization p))^((1:ℝ)/32)):=by rw [prod_mul_distrib]
   _≤M^N*∏ p∈q.primeFactors,((p:ℝ)^(q.factorization p))^((1:ℝ)/32):=by
       gcongr
       rw [prod_ite,prod_const_one,mul_one,prod_const]
       have hsub:q.primeFactors.filter (·<N)⊆range N:=by
         intro p hp;exact mem_range.mpr (mem_filter.mp hp).2
       have hcard_le:(q.primeFactors.filter (·<N)).card≤N:=by simpa using card_le_card hsub
       exact pow_le_pow_right₀ hM1 hcard_le
lemma norm_eUnit_sub_one {q u:ℕ} (hu1:1≤u) (huq:u<q) : ‖eUnit q (u:ℤ)-1‖=2*Real.sin (pi*(u:ℝ)/(q:ℝ)):=by
 set θ:ℝ:=pi*(u:ℝ)/(q:ℝ)
 have hq:(0:ℝ)<(q:ℝ):=by exact_mod_cast lt_of_le_of_lt (Nat.zero_le u) huq
 have hθ_pos:0<θ:=by
   have hu:(0:ℝ)<(u:ℝ):=by exact_mod_cast hu1
   exact div_pos (mul_pos pi_pos hu) hq
 have hθ_lt:θ<pi:=by
   rw [div_lt_iff₀ hq]
   have hu:(u:ℝ)<(q:ℝ):=by exact_mod_cast huq
   nlinarith [pi_pos]
 have hsin_pos:0≤Real.sin θ:=le_of_lt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
 have hfact:eUnit q (u:ℤ)-1 =Complex.exp ((θ:ℂ)*Complex.I) *(Complex.exp ((θ:ℂ)*Complex.I)-Complex.exp (-(θ:ℂ)*Complex.I)):=by
   unfold eUnit;rw [mul_sub,← Complex.exp_add,← Complex.exp_add]
   have h1:(θ:ℂ)*Complex.I+(θ:ℂ)*Complex.I =2*(pi:ℂ)*Complex.I*((u:ℤ):ℂ)/(q:ℂ):=by
     simp only [θ];push_cast;ring
   have h2:(θ:ℂ)*Complex.I+-(θ:ℂ)*Complex.I=0:=by ring
   rw [h1,h2,Complex.exp_zero]
 have hdiff:Complex.exp ((θ:ℂ)*Complex.I)-Complex.exp (-(θ:ℂ)*Complex.I) =2*Complex.I*(Real.sin θ:ℂ):=by
   rw [Complex.ofReal_sin,Complex.sin]
   have hI:Complex.I*Complex.I=-1:=Complex.I_mul_I
   linear_combination (Complex.exp ((θ:ℂ)*Complex.I)-Complex.exp (-(θ:ℂ)*Complex.I))*hI
 rw [hfact,hdiff,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,norm_of_nonneg hsin_pos]
lemma norm_sum_Icc_eUnit_le {q u:ℕ} (hu1:1≤u) (huq:u<q) (a b:ℤ) : ‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ (q:ℝ)/(2*(min u (q-u):ℕ)):=by
 have hq:0<q:=lt_of_le_of_lt (Nat.zero_le u) huq
 have hqR:(0:ℝ)<(q:ℝ):=by exact_mod_cast hq
 have hmin_pos:0< min u (q-u):=lt_min hu1 (Nat.sub_pos_of_lt huq)
 have hmin_posR:(0:ℝ)<(min u (q-u):ℕ):=by exact_mod_cast hmin_pos
 have hsin_lb:2*((min u (q-u):ℕ):ℝ)/(q:ℝ) ≤ Real.sin (pi*(u:ℝ)/(q:ℝ)):=by
   have hmin_le:2*min u (q-u)≤q:=by omega
   set t:ℝ:=pi*((min u (q-u):ℕ):ℝ)/(q:ℝ)
   have ht0:0≤t:=by positivity
   have htpi:t≤pi/2:=by
     simp only [t]
     rw [div_le_div_iff₀ hqR (by norm_num:(0:ℝ)<2)]
     have hminR:2*((min u (q-u):ℕ):ℝ)≤(q:ℝ):=by exact_mod_cast hmin_le
     nlinarith [pi_pos]
   have hsin_eq:Real.sin (pi*(u:ℝ)/(q:ℝ))=Real.sin t:=by
     by_cases hle:u≤q-u
     · simp [t,min_eq_left hle]
     · have hmin:min u (q-u)=q-u:=min_eq_right (le_of_not_ge hle)
       rw [show t=pi-pi*(u:ℝ)/(q:ℝ) by
         simp only [t,hmin,Nat.cast_sub huq.le]
         field_simp [hqR.ne']]
       rw [Real.sin_pi_sub]
   rw [hsin_eq]
   have hmul:=Real.mul_le_sin ht0 htpi
   calc 2*((min u (q-u):ℕ):ℝ)/(q:ℝ)
       = (2/pi)*t:=by
         simp only [t];field_simp [pi_ne_zero,hqR.ne']
     _≤Real.sin t:=hmul
 have hsin_pos:0<Real.sin (pi*(u:ℝ)/(q:ℝ)) :=lt_of_lt_of_le (by positivity) hsin_lb
 by_cases hab:b<a
 · rw [Icc_eq_empty (not_le.mpr hab),sum_empty,norm_zero]
   positivity
 · push Not at hab
   set n:ℕ:=(b-a+1).toNat
   have hn:(n:ℤ)=b-a+1:=Int.toNat_of_nonneg (by omega)
   have hsum_eq:∑ x∈Icc a b,eUnit q ((u:ℤ)*x) =eUnit q ((u:ℤ)*a)*∑ k∈range n,(eUnit q (u:ℤ))^k:=by
     rw [mul_sum]
     refine sum_bij (fun x _=>(x-a).toNat) ?_ ?_ ?_ ?_
     · intro x hx
       rw [mem_Icc] at hx;rw [mem_range];omega
     · intro x₁ hx₁ x₂ hx₂ h
       rw [mem_Icc] at hx₁ hx₂;omega
     · intro k hk
       rw [mem_range] at hk
       refine ⟨a+(k:ℤ),?_,?_⟩
       · rw [mem_Icc]
         omega
       · omega
     · intro x hx
       rw [mem_Icc] at hx;rw [← eUnit_mul_nat,← eUnit_add]
       congr 1
       have hxa:(((x-a).toNat:ℕ):ℤ)=x-a:=Int.toNat_of_nonneg (by omega)
       rw [hxa];ring
   have hgeom:‖eUnit q (u:ℤ)-1‖*‖∑ k∈range n,(eUnit q (u:ℤ))^k‖≤2:=by
     rw [← norm_mul,mul_comm,geom_sum_mul]
     calc ‖(eUnit q (u:ℤ))^n-1‖
         ≤ ‖(eUnit q (u:ℤ))^n‖+‖(1:ℂ)‖:=norm_sub_le _ _
       _=1+1:=by rw [norm_pow,norm_eUnit,one_pow,norm_one]
       _=2:=by norm_num
   rw [hsum_eq,norm_mul,norm_eUnit,one_mul];rw [norm_eUnit_sub_one hu1 huq] at hgeom
   have h1:‖∑ k∈range n,(eUnit q (u:ℤ))^k‖ ≤ 1/Real.sin (pi*(u:ℝ)/(q:ℝ)):=by
     rw [le_div_iff₀ hsin_pos];linarith
   have h2:1/Real.sin (pi*(u:ℝ)/(q:ℝ)) ≤ (q:ℝ)/(2*(min u (q-u):ℕ)):=by
     rw [div_le_div_iff₀ hsin_pos (by positivity)]
     rw [one_mul]
     have h3:=(div_le_iff₀ hqR).mp hsin_lb
     linarith
   exact le_trans h1 h2
lemma harmonic_Ico_le_log_add_one (q:ℕ) (hq:0<q) : ∑ u∈Ico 1 q,(1/(u:ℝ))≤log (q:ℝ)+1:=by
 cases q with
 | zero=>omega
 | succ m =>
   cases m with
   | zero=>simp
   | succ k =>
     have hstep:∀ n:ℕ,1≤n → ∑ u∈Ico 1 (n+1),(1/(u:ℝ))≤log (n:ℝ)+1:=by
       intro n hn
       induction n with
       | zero=>omega
       | succ n ih =>
         cases n with
         | zero =>
           simp
         | succ r =>
           have hsplit:Ico 1 (r+2+1)=insert (r+2) (Ico 1 (r+2)):=by
             ext x
             simp only [mem_Ico,Finset.mem_insert];omega
           rw [hsplit,sum_insert (by simp)]
           have hih:=ih (Nat.succ_pos r)
           have hlog:1/((r+2:ℕ):ℝ) ≤ log ((r+2:ℕ):ℝ)-log ((r+1:ℕ):ℝ):=by
             have hr1:(0:ℝ)<((r+1:ℕ):ℝ):=by positivity
             have hr2:(0:ℝ)<((r+2:ℕ):ℝ):=by positivity
             have hle:((r+1:ℕ):ℝ)/((r+2:ℕ):ℝ) ≤ Real.exp (-(1/((r+2:ℕ):ℝ))):=by
               have h1:1+(-(1/((r+2:ℕ):ℝ))) =((r+1:ℕ):ℝ)/((r+2:ℕ):ℝ):=by
                 push_cast;field_simp [hr2.ne'];ring
               rw [← h1];linarith [add_one_le_exp (-(1/((r+2:ℕ):ℝ)))]
             have hlog1:=log_le_log (div_pos hr1 hr2) hle
             rw [log_div hr1.ne' hr2.ne',log_exp] at hlog1;linarith
           linarith
     have h1:=hstep (k+1) (Nat.succ_pos k)
     have h2:log ((k+1:ℕ):ℝ)≤log ((k+2:ℕ):ℝ):=by
       apply log_le_log (by positivity)
       exact_mod_cast Nat.le_succ (k+1)
     linarith
lemma interval_fourier_sum_bound_general (q:ℕ) (hq:0<q) (a b:ℤ) : ∑ u∈Ico 1 q,‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1):=by
 have hqR:(0:ℝ)≤(q:ℝ):=Nat.cast_nonneg q
 have hlog:0≤log (q:ℝ):=log_nonneg (by exact_mod_cast hq)
 have h1:∑ u∈Ico 1 q,‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ ∑ u∈Ico 1 q,(q:ℝ)/(2*((min u (q-u):ℕ):ℝ)):=by
   apply sum_le_sum
   intro u hu;rw [mem_Ico] at hu;exact norm_sum_Icc_eUnit_le hu.1 hu.2 a b
 have h2:∑ u∈Ico 1 q,(q:ℝ)/(2*((min u (q-u):ℕ):ℝ)) ≤ ((q:ℝ)/2)*∑ u∈Ico 1 q,(1/(u:ℝ)+1/((q-u:ℕ):ℝ)):=by
   rw [mul_sum]
   apply sum_le_sum
   intro u hu;rw [mem_Ico] at hu
   have hu_pos:(0:ℝ)<(u:ℝ):=by exact_mod_cast hu.1
   have hqu_pos:(0:ℝ)<((q-u:ℕ):ℝ):=by exact_mod_cast Nat.sub_pos_of_lt hu.2
   have hinv:1/((min u (q-u):ℕ):ℝ)≤1/(u:ℝ)+1/((q-u:ℕ):ℝ):=by
     by_cases hle:u≤q-u
     · rw [min_eq_left hle]
       have:0≤1/((q-u:ℕ):ℝ):=by positivity
       linarith
     · rw [min_eq_right (le_of_not_ge hle)]
       have:0≤1/(u:ℝ):=by positivity
       linarith
   calc (q:ℝ)/(2*((min u (q-u):ℕ):ℝ))
       = ((q:ℝ)/2)*(1/((min u (q-u):ℕ):ℝ)):=by ring
     _≤((q:ℝ)/2)*(1/(u:ℝ)+1/((q-u:ℕ):ℝ)) :=mul_le_mul_of_nonneg_left hinv (by positivity)
 have hsym:∑ u∈Ico 1 q,(1/((q-u:ℕ):ℝ)) =∑ u∈Ico 1 q,(1/(u:ℝ)):=by
   refine sum_bij (fun u _=>q-u) ?_ ?_ ?_ ?_
   · intro u hu
     rw [mem_Ico] at hu ⊢;omega
   · intro u₁ hu₁ u₂ hu₂ h
     rw [mem_Ico] at hu₁ hu₂;omega
   · intro v hv
     rw [mem_Ico] at hv
     exact ⟨q-v,mem_Ico.mpr (by omega),by omega⟩
   · intro u _
     rfl
 have h3:((q:ℝ)/2)*∑ u∈Ico 1 q,(1/(u:ℝ)+1/((q-u:ℕ):ℝ)) =(q:ℝ)*∑ u∈Ico 1 q,(1/(u:ℝ)):=by
   rw [sum_add_distrib,hsym];ring
 have h4:=harmonic_Ico_le_log_add_one q hq
 calc ∑ u∈Ico 1 q,‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖
     ≤ (q:ℝ)*∑ u∈Ico 1 q,(1/(u:ℝ)):=by linarith
   _≤(q:ℝ)*(log (q:ℝ)+1):=mul_le_mul_of_nonneg_left h4 hqR
   _≤2*(q:ℝ)*(log (q:ℝ)+1):=by nlinarith
theorem interval_fourier_sum_bound (q:ℕ) (hq:0<q) (a b:ℤ) (_h:b-a+1≤q) : ∑ u∈Ico 1 q,‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1) :=interval_fourier_sum_bound_general q hq a b
theorem interval_fourier_gcd_one_bound (q:ℕ) (hq:0<q) (a b:ℤ) (_h:b-a+1≤q) : ∑ u∈Ico 1 q,(Nat.gcd u q:ℝ)*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ):=by
 have hq0:q≠0:=Nat.ne_of_gt hq
 have hmaps:∀ u∈Ico 1 q,Nat.gcd u q∈q.divisors:=fun u _ =>
   Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right u q,hq0⟩
 rw [← sum_fiberwise_of_maps_to hmaps]
 calc ∑ g∈q.divisors,
       ∑ u∈(Ico 1 q).filter (fun u=>Nat.gcd u q=g),(Nat.gcd u q:ℝ)*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖
     ≤ ∑ _g∈q.divisors,(2*(q:ℝ)*(log q+1)):=by
       apply sum_le_sum
       intro g hg
       have hg_dvd:g∣q:=(Nat.mem_divisors.mp hg).1
       have hg_pos:0<g:=Nat.pos_of_dvd_of_pos hg_dvd hq
       set q':=q/g
       have hgq':g*q'=q:=Nat.mul_div_cancel' hg_dvd
       have hq'_pos:0<q':=by
         rcases Nat.eq_zero_or_pos q' with h0 | hpos
         · rw [h0,mul_zero] at hgq'
           omega
         · exact hpos
       have hq'_le:q'≤q:=Nat.div_le_self q g
       have hsum_le : ∑ u∈(Ico 1 q).filter (fun u=>Nat.gcd u q=g),(Nat.gcd u q:ℝ)*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ ∑ k∈Ico 1 q',(g:ℝ)*‖∑ x∈Icc a b,eUnit q' ((k:ℤ)*x)‖:=by
         set S:=(Ico 1 q).filter (fun u=>Nat.gcd u q=g)
         have hrewrite : ∑ u∈S,(Nat.gcd u q:ℝ)*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ =∑ k∈S.image (·/g),(g:ℝ)*‖∑ x∈Icc a b,eUnit q' ((k:ℤ)*x)‖:=by
           rw [sum_image]
           · apply sum_congr rfl
             intro u hu
             have hgu:g∣u:=(mem_filter.mp hu).2 ▸ Nat.gcd_dvd_left u q
             have h1:g*(u/g)=u:=Nat.mul_div_cancel' hgu
             rw [(mem_filter.mp hu).2]
             congr 1
             apply congrArg norm
             apply sum_congr rfl
             intro x _
             conv_lhs=>rw [← hgq',← h1]
             push_cast;rw [mul_assoc];exact eUnit_mul_cancel hg_pos _
           · intro u₁ hu₁ u₂ hu₂ hdiv
             dsimp only at hdiv
             have h1:g*(u₁/g)=u₁ :=Nat.mul_div_cancel' ((mem_filter.mp hu₁).2 ▸ Nat.gcd_dvd_left u₁ q)
             have h2:g*(u₂/g)=u₂ :=Nat.mul_div_cancel' ((mem_filter.mp hu₂).2 ▸ Nat.gcd_dvd_left u₂ q)
             rw [← h1,← h2,hdiv]
         rw [hrewrite]
         apply sum_le_sum_of_subset_of_nonneg
         · intro k hk
           rcases Finset.mem_image.mp hk with ⟨u,hu,rfl⟩
           rw [mem_filter,mem_Ico] at hu
           rcases hu with ⟨⟨hu1,hu2⟩,hgcd⟩
           have hgu:g∣u:=hgcd ▸ Nat.gcd_dvd_left u q
           have hmul:g*(u/g)=u:=Nat.mul_div_cancel' hgu
           rw [mem_Ico]
           constructor
           · exact Nat.div_pos (Nat.le_of_dvd (by omega) hgu) hg_pos
           · nlinarith
         · intro k _ _
           positivity
       calc ∑ u∈(Ico 1 q).filter (fun u=>Nat.gcd u q=g),
             (Nat.gcd u q:ℝ)*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖
           ≤ ∑ k∈Ico 1 q',(g:ℝ)*‖∑ x∈Icc a b,eUnit q' ((k:ℤ)*x)‖:=hsum_le
         _=(g:ℝ)*∑ k∈Ico 1 q',‖∑ x∈Icc a b,eUnit q' ((k:ℤ)*x)‖:=by rw [← mul_sum]
         _≤(g:ℝ)*(2*(q':ℝ)*(log q'+1)):=by
             apply mul_le_mul_of_nonneg_left
             · exact interval_fourier_sum_bound_general q' hq'_pos a b
             · exact Nat.cast_nonneg g
         _=2*(q:ℝ)*(log q'+1):=by
             have hgq'R:(g:ℝ)*(q':ℝ)=(q:ℝ):=by exact_mod_cast hgq'
             linear_combination 2*(log q'+1)*hgq'R
         _≤2*(q:ℝ)*(log q+1):=by
             have hlog_le:log (q':ℝ)≤log (q:ℝ) :=log_le_log (by exact_mod_cast hq'_pos) (by exact_mod_cast hq'_le)
             have hqR:(0:ℝ)≤(q:ℝ):=Nat.cast_nonneg q
             nlinarith
   _=2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ):=by rw [sum_const,nsmul_eq_mul,mul_comm]
theorem interval_fourier_gcd_bound (q:ℕ) (hq:0<q) (a b:ℤ) (h:b-a+1≤q) : ∑ u∈Ico 1 q,((Nat.gcd u q:ℝ)^((1:ℝ)/4)) *‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ):=by
 calc ∑ u∈Ico 1 q,((Nat.gcd u q:ℝ)^((1:ℝ)/4)) *
         ‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖
     ≤ ∑ u∈Ico 1 q,(Nat.gcd u q:ℝ) *‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖:=by
       apply sum_le_sum
       intro u _
       apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
       have hg1:(1:ℝ)≤(Nat.gcd u q:ℝ):=by
         exact_mod_cast Nat.gcd_pos_of_pos_right u hq
       calc (Nat.gcd u q:ℝ)^((1:ℝ)/4)
           ≤ (Nat.gcd u q:ℝ)^(1:ℝ) :=rpow_le_rpow_of_exponent_le hg1 (by norm_num)
         _=(Nat.gcd u q:ℝ):=rpow_one _
   _≤2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ) :=interval_fourier_gcd_one_bound q hq a b h
lemma eUnit_mul_coprime {a b:ℕ} (ha:0<a) (hb:0<b) (hab:Nat.Coprime a b) (z:ℤ) : eUnit (a*b) z=eUnit a (Nat.gcdB a b*z)*eUnit b (Nat.gcdA a b*z):=by
 have hbez:(a:ℤ)*Nat.gcdA a b+(b:ℤ)*Nat.gcdB a b=1:=by
   have h:=Nat.gcd_eq_gcd_ab a b
   rw [hab.gcd_eq_one] at h;exact h.symm
 have hbezC:(a:ℂ)*(Nat.gcdA a b:ℂ)+(b:ℂ)*(Nat.gcdB a b:ℂ)=1:=by
   exact_mod_cast hbez
 have haC:(a:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
 have hbC:(b:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
 have hfrac:(1:ℂ)/((a:ℂ)*(b:ℂ)) =(Nat.gcdB a b:ℂ)/(a:ℂ)+(Nat.gcdA a b:ℂ)/(b:ℂ):=by
   field_simp [haC,hbC];linear_combination hbezC.symm
 unfold eUnit;rw [← Complex.exp_add]
 congr 1
 push_cast
 have h1:2*(pi:ℂ)*Complex.I*(z:ℂ)/((a:ℂ)*(b:ℂ)) =(2*(pi:ℂ)*Complex.I*(z:ℂ))*(1/((a:ℂ)*(b:ℂ))):=by ring
 rw [h1,hfrac];ring
lemma int_gcd_mul_coprime_left {c u:ℤ} {a:ℕ} (hc:IsCoprime c (a:ℤ)) : Int.gcd (c*u) (a:ℤ)=Int.gcd u (a:ℤ):=by
 have hcop:Nat.Coprime c.natAbs a:=by
   have h:=Int.isCoprime_iff_nat_coprime.mp hc
   simpa using h
 simp only [Int.gcd,Int.natAbs_mul,Int.natAbs_natCast];exact hcop.gcd_mul_left_cancel u.natAbs
lemma int_gcd_mul_right_coprime (u:ℤ) {a b:ℕ} (hab:Nat.Coprime a b) : Int.gcd u ((a*b:ℕ):ℤ)=Int.gcd u (a:ℤ)*Int.gcd u (b:ℤ):=by
 simp only [Int.gcd,Int.natAbs_natCast];exact hab.gcd_mul u.natAbs
lemma isCoprime_gcdB_left {a b:ℕ} (hab:Nat.Coprime a b) : IsCoprime (Nat.gcdB a b) (a:ℤ):=by
 refine ⟨(b:ℤ),Nat.gcdA a b,?_⟩
 have h:=Nat.gcd_eq_gcd_ab a b
 rw [hab.gcd_eq_one] at h;push_cast at h;linarith
lemma isCoprime_gcdA_right {a b:ℕ} (hab:Nat.Coprime a b) : IsCoprime (Nat.gcdA a b) (b:ℤ):=by
 refine ⟨(a:ℤ),Nat.gcdB a b,?_⟩
 have h:=Nat.gcd_eq_gcd_ab a b
 rw [hab.gcd_eq_one] at h;push_cast at h;linarith
lemma kloosterman_mul_coprime {a b:ℕ} [NeZero a] [NeZero b] (hab:Nat.Coprime a b) (u v:ℤ) : kloosterman (a*b) u v =kloosterman a (Nat.gcdB a b*u) (Nat.gcdB a b*v) *kloosterman b (Nat.gcdA a b*u) (Nat.gcdA a b*v):=by
 have ha:0<a:=Nat.pos_of_ne_zero (NeZero.ne a)
 have hb:0<b:=Nat.pos_of_ne_zero (NeZero.ne b)
 rw [kloosterman_eq_sum,kloosterman_eq_sum,kloosterman_eq_sum]
 let e:ZMod (a*b) ≃+* ZMod a × ZMod b:=ZMod.chineseRemainder hab
 let φ:(ZMod (a*b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=(Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
 have hfst:∀ x:(ZMod (a*b))ˣ,(((x:ZMod (a*b)).val:ℕ):ZMod a) =(((((φ x).1:(ZMod a)ˣ):ZMod a).val:ℕ):ZMod a):=by
   intro x;rw [ZMod.natCast_zmod_val]
   have h1:(((φ x).1:(ZMod a)ˣ):ZMod a)=(e (x:ZMod (a*b))).1:=rfl
   rw [h1]
   have h2:(e (x:ZMod (a*b))).1=ZMod.cast (x:ZMod (a*b)):=by
     change (ZMod.castHom (show a.lcm b∣a*b by simp [Nat.lcm_dvd_iff])
       (ZMod a × ZMod b) (x:ZMod (a*b))).1=ZMod.cast (x:ZMod (a*b))
     simp [ZMod.castHom_apply]
   rw [h2,ZMod.cast_eq_val]
 have hsnd:∀ x:(ZMod (a*b))ˣ,(((x:ZMod (a*b)).val:ℕ):ZMod b) =(((((φ x).2:(ZMod b)ˣ):ZMod b).val:ℕ):ZMod b):=by
   intro x;rw [ZMod.natCast_zmod_val]
   have h1:(((φ x).2:(ZMod b)ˣ):ZMod b)=(e (x:ZMod (a*b))).2:=rfl
   rw [h1]
   have h2:(e (x:ZMod (a*b))).2=ZMod.cast (x:ZMod (a*b)):=by
     change (ZMod.castHom (show a.lcm b∣a*b by simp [Nat.lcm_dvd_iff])
       (ZMod a × ZMod b) (x:ZMod (a*b))).2=ZMod.cast (x:ZMod (a*b))
     simp [ZMod.castHom_apply]
   rw [h2,ZMod.cast_eq_val]
 have hterm:∀ x:(ZMod (a*b))ˣ,eUnit (a*b) (u*((x:ZMod (a*b)).val:ℤ) +v*(((x⁻¹:(ZMod (a*b))ˣ):ZMod (a*b)).val:ℤ)) =eUnit a ((Nat.gcdB a b*u)*(((φ x).1:ZMod a).val:ℤ) +(Nat.gcdB a b*v)*(((((φ x).1)⁻¹:(ZMod a)ˣ):ZMod a).val:ℤ)) *eUnit b ((Nat.gcdA a b*u)*(((φ x).2:ZMod b).val:ℤ) +(Nat.gcdA a b*v)*(((((φ x).2)⁻¹:(ZMod b)ˣ):ZMod b).val:ℤ)):=by
   intro x;rw [eUnit_mul_coprime ha hb hab]
   have hinv1:((φ (x⁻¹)).1)=((φ x).1)⁻¹:=by
     rw [map_inv];rfl
   have hinv2:((φ (x⁻¹)).2)=((φ x).2)⁻¹:=by
     rw [map_inv];rfl
   congr 1
   · apply eUnit_eq_of_zmod_eq ha
     push_cast;rw [hfst x,hfst (x⁻¹),hinv1];ring
   · apply eUnit_eq_of_zmod_eq hb
     push_cast;rw [hsnd x,hsnd (x⁻¹),hinv2];ring
 simp_rw [hterm]
 trans ∑ p:(ZMod a)ˣ × (ZMod b)ˣ,eUnit a ((Nat.gcdB a b*u)*((p.1:ZMod a).val:ℤ) +(Nat.gcdB a b*v)*(((p.1⁻¹:(ZMod a)ˣ):ZMod a).val:ℤ)) *eUnit b ((Nat.gcdA a b*u)*((p.2:ZMod b).val:ℤ) +(Nat.gcdA a b*v)*(((p.2⁻¹:(ZMod b)ˣ):ZMod b).val:ℤ))
 · exact Fintype.sum_equiv φ.toEquiv _ _ (fun _=>rfl)
 · rw [Fintype.sum_prod_type,sum_mul_sum]
lemma ramanujan_mul_coprime {a b:ℕ} [NeZero a] [NeZero b] (hab:Nat.Coprime a b) (u:ℤ) : ramanujan (a*b) u=ramanujan a (Nat.gcdB a b*u)*ramanujan b (Nat.gcdA a b*u):=by rw [ramanujan_eq_kloosterman_zero,ramanujan_eq_kloosterman_zero,ramanujan_eq_kloosterman_zero,kloosterman_mul_coprime hab u 0,mul_zero,mul_zero]
lemma ramanujan_one (u:ℤ):‖ramanujan 1 u‖≤(Int.gcd u 1:ℝ):=by
 rw [ramanujan_eq_sum]
 have h1:∑ x:(ZMod 1)ˣ,eUnit 1 (u*((x:ZMod 1).val:ℤ))=1:=by
   have:Unique (ZMod 1)ˣ:=inferInstance
   rw [Fintype.sum_unique]
   exact (eUnit_eq_one_iff Nat.one_pos _).mpr (by simp)
 rw [h1,norm_one];simp
lemma ramanujan_prime_pow {p k:ℕ} [Fact p.Prime] (hk:0<k) (u:ℤ) : ‖ramanujan (p^k) u‖≤(Int.gcd u (p^k):ℝ):=by
 have hp:p.Prime:=Fact.out
 have hpk_pos:0<p^k:=pow_pos hp.pos k
 have hpk_eq:p*p^(k-1)=p^k:=by
   cases k with
   | zero=>omega
   | succ m =>
     simp [pow_succ']
 rw [ramanujan_eq_sum]
 have hsum_units : ∑ x:(ZMod (p^k))ˣ,eUnit (p^k) (u*((x:ZMod (p^k)).val:ℤ)) =∑ x∈univ.filter (fun x:ZMod (p^k)=>¬ p∣x.val),eUnit (p^k) (u*(x.val:ℤ)):=by
   trans ∑ x:{ x:ZMod (p^k) // Nat.Coprime x.val (p^k) },eUnit (p^k) (u*((x:ZMod (p^k)).val:ℤ))
   · exact Fintype.sum_equiv (ZMod.unitsEquivCoprime (n:=p^k)) _ _ (fun _=>rfl)
   · rw [← sum_subtype (univ.filter (fun x:ZMod (p^k)=>¬ p∣x.val)) (f:=fun x:ZMod (p^k)=>eUnit (p^k) (u*(x.val:ℤ)))]
     intro x;simp only [mem_filter,mem_univ,true_and];rw [Nat.coprime_pow_right_iff hk,Nat.coprime_comm,hp.coprime_iff_not_dvd]
 have hsum_div : ∑ x∈univ.filter (fun x:ZMod (p^k)=>p∣x.val),eUnit (p^k) (u*(x.val:ℤ)) =∑ y:ZMod (p^(k-1)),eUnit (p^(k-1)) (u*(y.val:ℤ)):=by
   symm
   refine sum_bij (fun (y:ZMod (p^(k-1))) _=>((p*y.val:ℕ):ZMod (p^k)))
     ?_ ?_ ?_ ?_
   · intro y _
     simp only [mem_filter,mem_univ,true_and]
     have hlt:p*y.val<p^k:=by
       rw [← hpk_eq];exact Nat.mul_lt_mul_of_pos_left y.val_lt hp.pos
     rw [ZMod.val_natCast_of_lt hlt];exact dvd_mul_right p y.val
   · intro y₁ _ y₂ _ h
     have hlt₁:p*y₁.val<p^k:=by
       rw [← hpk_eq];exact Nat.mul_lt_mul_of_pos_left y₁.val_lt hp.pos
     have hlt₂:p*y₂.val<p^k:=by
       rw [← hpk_eq];exact Nat.mul_lt_mul_of_pos_left y₂.val_lt hp.pos
     have hval:=congrArg ZMod.val h
     rw [ZMod.val_natCast_of_lt hlt₁,ZMod.val_natCast_of_lt hlt₂] at hval;exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos hval)
   · intro x hx
     simp only [mem_filter,mem_univ,true_and] at hx
     have hlt:x.val/p<p^(k-1):=by
       have h1:x.val<p*p^(k-1):=hpk_eq.symm ▸ x.val_lt
       exact Nat.div_lt_of_lt_mul h1
     refine ⟨((x.val/p:ℕ):ZMod (p^(k-1))),mem_univ _,?_⟩
     rw [ZMod.val_natCast_of_lt hlt,Nat.mul_div_cancel' hx,ZMod.natCast_zmod_val]
   · intro y _
     have hlt:p*y.val<p^k:=by
       rw [← hpk_eq];exact Nat.mul_lt_mul_of_pos_left y.val_lt hp.pos
     rw [ZMod.val_natCast_of_lt hlt]
     conv_rhs=>rw [← hpk_eq]
     push_cast
     rw [show u*((p:ℤ)*(y.val:ℤ))=(p:ℤ)*(u*(y.val:ℤ)) by ring]
     exact (eUnit_mul_cancel hp.pos _).symm
 have hsplit:=sum_filter_add_sum_filter_not (univ:Finset (ZMod (p^k)))
   (fun x:ZMod (p^k)=>p∣x.val) (fun x=>eUnit (p^k) (u*(x.val:ℤ)))
 have hram_eq : ∑ x:(ZMod (p^k))ˣ,eUnit (p^k) (u*((x:ZMod (p^k)).val:ℤ)) =(if ((p^k:ℕ):ℤ)∣u then ((p^k:ℕ):ℂ) else 0) - (if ((p^(k-1):ℕ):ℤ)∣u then ((p^(k-1):ℕ):ℂ) else 0):=by
   rw [hsum_units]
   have hsub:∑ x∈univ.filter (fun x:ZMod (p^k)=>¬ p∣x.val),eUnit (p^k) (u*(x.val:ℤ)) =(∑ x:ZMod (p^k),eUnit (p^k) (u*(x.val:ℤ))) - (∑ x∈univ.filter (fun x:ZMod (p^k)=>p∣x.val),eUnit (p^k) (u*(x.val:ℤ))):=eq_sub_of_add_eq' hsplit
   rw [hsub,hsum_div,sum_eUnit_zmod,sum_eUnit_zmod]
 rw [hram_eq]
 have hdvd_step:((p^(k-1):ℕ):ℤ)∣((p^k:ℕ):ℤ):=by
   exact_mod_cast (⟨p,by rw [mul_comm,hpk_eq]⟩:p^(k-1)∣p^k)
 by_cases h1:((p^k:ℕ):ℤ)∣u
 · have h2:((p^(k-1):ℕ):ℤ)∣u:=dvd_trans hdvd_step h1
   rw [if_pos h1,if_pos h2]
   have hle:p^(k-1)≤p^k:=Nat.pow_le_pow_right hp.pos (Nat.sub_le k 1)
   have hnorm:‖((p^k:ℕ):ℂ)-((p^(k-1):ℕ):ℂ)‖ =((p^k:ℕ):ℝ)-((p^(k-1):ℕ):ℝ):=by
     rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,norm_of_nonneg]
     have:((p^(k-1):ℕ):ℝ)≤((p^k:ℕ):ℝ):=by exact_mod_cast hle
     linarith
   rw [hnorm]
   have hgcd:p^k∣Int.gcd u ((p^k:ℕ):ℤ):=by
     rw [Int.dvd_gcd_iff]
     exact ⟨by exact_mod_cast h1,dvd_refl _⟩
   have hgcd_pos:0<Int.gcd u ((p^k:ℕ):ℤ) :=Int.gcd_pos_of_ne_zero_right u (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpk_pos))
   have hgcd_ge:p^k≤Int.gcd u ((p^k:ℕ):ℤ):=Nat.le_of_dvd hgcd_pos hgcd
   have hgcd_geR:((p^k:ℕ):ℝ)≤(Int.gcd u ((p^k:ℕ):ℤ):ℝ):=by
     exact_mod_cast hgcd_ge
   push_cast at hgcd_geR
   have hnonneg:(0:ℝ)≤(p:ℝ)^(k-1):=by positivity
   push_cast;linarith
 · rw [if_neg h1]
   by_cases h2:((p^(k-1):ℕ):ℤ)∣u
   · rw [if_pos h2,zero_sub,norm_neg,Complex.norm_natCast]
     have hgcd:p^(k-1)∣Int.gcd u ((p^k:ℕ):ℤ):=by
       rw [Int.dvd_gcd_iff]
       exact ⟨by exact_mod_cast h2,hdvd_step⟩
     have hgcd_pos:0<Int.gcd u ((p^k:ℕ):ℤ) :=Int.gcd_pos_of_ne_zero_right u (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpk_pos))
     have hgcd_ge:p^(k-1)≤Int.gcd u ((p^k:ℕ):ℤ):=Nat.le_of_dvd hgcd_pos hgcd
     have hgcd_geR:((p^(k-1):ℕ):ℝ)≤(Int.gcd u ((p^k:ℕ):ℤ):ℝ):=by
       exact_mod_cast hgcd_ge
     simpa using hgcd_geR
   · rw [if_neg h2,sub_self,norm_zero]
     exact Nat.cast_nonneg _
theorem ramanujan_bound (q:ℕ) [hq:NeZero q] (u:ℤ) : ‖ramanujan q u‖≤(Int.gcd u q:ℝ):=by
 revert hq
 induction q using Nat.recOnPosPrimePosCoprime generalizing u with
 | zero =>
   intro h0;exact absurd rfl h0.out
 | one =>
   intro _;exact ramanujan_one u
 | prime_pow p k hp hk =>
   intro _
   have:Fact p.Prime:=⟨hp⟩
   exact ramanujan_prime_pow hk u
 | coprime a b ha1 hb1 hab iha ihb =>
   intro _
   have:NeZero a:=⟨by omega⟩
   have:NeZero b:=⟨by omega⟩
   rw [ramanujan_mul_coprime hab u,norm_mul]
   have h1:=iha (Nat.gcdB a b*u)
   have h2:=ihb (Nat.gcdA a b*u)
   rw [int_gcd_mul_coprime_left (isCoprime_gcdB_left hab)] at h1;rw [int_gcd_mul_coprime_left (isCoprime_gcdA_right hab)] at h2;rw [int_gcd_mul_right_coprime u hab,Nat.cast_mul];exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
lemma kloosterman_comm {q:ℕ} [NeZero q] (u v:ℤ) : kloosterman q u v=kloosterman q v u:=by
 rw [kloosterman_eq_sum,kloosterman_eq_sum]
 refine Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ ?_
 intro x;simp only [Equiv.inv_apply,inv_inv]
 congr 1
 ring
lemma kloosterman_one (u v:ℤ):‖kloosterman 1 u v‖≤1:=by
 rw [kloosterman_eq_sum]
 have h1:∑ x:(ZMod 1)ˣ,eUnit 1 (u*((x:ZMod 1).val:ℤ)+v*(((x⁻¹:(ZMod 1)ˣ):ZMod 1).val:ℤ))=1:=by
   have:Unique (ZMod 1)ˣ:=inferInstance
   rw [Fintype.sum_unique]
   exact (eUnit_eq_one_iff Nat.one_pos _).mpr (by simp)
 rw [h1,norm_one]
lemma norm_kloosterman_le {q:ℕ} [NeZero q] (u v:ℤ) : ‖kloosterman q u v‖≤(q:ℝ):=by
 rw [kloosterman_eq_sum]
 calc ‖∑ x:(ZMod q)ˣ,
         eUnit q (u*((x:ZMod q).val:ℤ)+v*(((x⁻¹:(ZMod q)ˣ):ZMod q).val:ℤ))‖
     ≤ ∑ x:(ZMod q)ˣ,‖eUnit q (u*((x:ZMod q).val:ℤ)+v*(((x⁻¹:(ZMod q)ˣ):ZMod q).val:ℤ))‖ :=norm_sum_le _ _
   _=(Fintype.card (ZMod q)ˣ:ℝ):=by simp [norm_eUnit]
   _≤(Fintype.card (ZMod q):ℝ):=by
       exact_mod_cast Fintype.card_le_of_injective Units.val Units.val_injective
   _=(q:ℝ):=by rw [ZMod.card]
lemma kloosterman_prime_mul_unit {p:ℕ} [Fact p.Prime] (b:(ZMod p)ˣ) (a:ZMod p) : kloosterman p (((b:ZMod p).val:ℕ):ℤ) (a.val:ℤ) =kloosterman p 1 ((((b:ZMod p)*a).val:ℕ):ℤ):=by
 have hp:p.Prime:=Fact.out
 rw [kloosterman_eq_sum,kloosterman_eq_sum]
 refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ ?_
 intro x
 have hmul:(Equiv.mulLeft b) x=b*x:=rfl
 rw [hmul]
 apply eUnit_eq_of_zmod_eq hp.pos
 push_cast;simp only [ZMod.natCast_zmod_val,one_mul,mul_inv]
 have hbb:(b:ZMod p)*(b:ZMod p)⁻¹=1:=mul_inv_cancel₀ b.ne_zero
 linear_combination -a*(x:ZMod p)⁻¹*hbb
lemma complex_norm_pow_four (z:ℂ) : ((‖z‖:ℂ)^4)=z*z*starRingEnd ℂ z*starRingEnd ℂ z:=by
 have h2:((‖z‖:ℂ)^2)=z*starRingEnd ℂ z:=by rw [Complex.mul_conj']
 have h4:((‖z‖:ℂ)^4)=((‖z‖:ℂ)^2)^2:=by ring
 rw [h4,h2];ring
lemma kloosterman_prime_fourth_moment {p:ℕ} [Fact p.Prime] : ∑ b:ZMod p,∑ a:ZMod p,‖kloosterman p (b.val:ℤ) (a.val:ℤ)‖^4 ≤ 3*(p:ℝ)^2*((p-1:ℕ):ℝ)^2:=by
 have hp:p.Prime:=Fact.out
 let K:ZMod p→ZMod p→ℂ:=fun b a=>kloosterman p (b.val:ℤ) (a.val:ℤ)
 let S4:Finset ((ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) :=univ.filter (fun q =>((q.1:ZMod p)+(q.2.1:ZMod p)=(q.2.2.1:ZMod p)+(q.2.2.2:ZMod p)) ∧(((q.1⁻¹:(ZMod p)ˣ):ZMod p)+((q.2.1⁻¹:(ZMod p)ˣ):ZMod p) =((q.2.2.1⁻¹:(ZMod p)ˣ):ZMod p)+((q.2.2.2⁻¹:(ZMod p)ˣ):ZMod p)))
 have hsumC : ((∑ b:ZMod p,∑ a:ZMod p,‖K b a‖^4:ℝ):ℂ) =((p:ℂ)*(p:ℂ))*(S4.card:ℂ):=by
   push_cast;simp_rw [complex_norm_pow_four]
   have hexpand:∀ b a:ZMod p,K b a*K b a*starRingEnd ℂ (K b a)*starRingEnd ℂ (K b a) =∑ x1:(ZMod p)ˣ,∑ x2:(ZMod p)ˣ,∑ x3:(ZMod p)ˣ,∑ x4:(ZMod p)ˣ,eUnit p ((b.val:ℤ)*(((x1:ZMod p).val:ℤ)+((x2:ZMod p).val:ℤ) - ((x3:ZMod p).val:ℤ)-((x4:ZMod p).val:ℤ))) *eUnit p ((a.val:ℤ)*((((x1⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ) +(((x2⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ) - (((x3⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ) - (((x4⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ))):=by
     intro b a;rw [mul_assoc,mul_assoc];simp only [K,kloosterman_eq_sum,map_sum,star_eUnit];simp_rw [sum_mul,mul_sum]
     refine sum_congr rfl fun x1 _=>?_
     refine sum_congr rfl fun x2 _=>?_
     refine sum_congr rfl fun x3 _=>?_
     refine sum_congr rfl fun x4 _=>?_
     rw [← eUnit_add,← eUnit_add,← eUnit_add,← eUnit_add]
     congr 1
     ring
   simp_rw [hexpand]
   have hswap : ∀ f:ZMod p→ZMod p→(ZMod p)ˣ→(ZMod p)ˣ→(ZMod p)ˣ→(ZMod p)ˣ→ℂ,∑ b:ZMod p,∑ a:ZMod p,∑ x1:(ZMod p)ˣ,∑ x2:(ZMod p)ˣ,∑ x3:(ZMod p)ˣ,∑ x4:(ZMod p)ˣ,f b a x1 x2 x3 x4 =∑ x1:(ZMod p)ˣ,∑ x2:(ZMod p)ˣ,∑ x3:(ZMod p)ˣ,∑ x4:(ZMod p)ˣ,∑ b:ZMod p,∑ a:ZMod p,f b a x1 x2 x3 x4:=by
     intro f;simp_rw [sum_comm (s:=(univ:Finset (ZMod p))) (t:=(univ:Finset (ZMod p)ˣ))]
   rw [hswap]
   have hinner:∀ x1 x2 x3 x4:(ZMod p)ˣ,∑ b:ZMod p,∑ a:ZMod p,eUnit p ((b.val:ℤ)*(((x1:ZMod p).val:ℤ)+((x2:ZMod p).val:ℤ) - ((x3:ZMod p).val:ℤ)-((x4:ZMod p).val:ℤ))) *eUnit p ((a.val:ℤ)*((((x1⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ) +(((x2⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ) - (((x3⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ) - (((x4⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ))) =
       if ((x1:ZMod p)+(x2:ZMod p)=(x3:ZMod p)+(x4:ZMod p)) ∧(((x1⁻¹:(ZMod p)ˣ):ZMod p)+((x2⁻¹:(ZMod p)ˣ):ZMod p) =((x3⁻¹:(ZMod p)ˣ):ZMod p)+((x4⁻¹:(ZMod p)ˣ):ZMod p))
       then (p:ℂ)*(p:ℂ) else 0:=by
     intro x1 x2 x3 x4;rw [← sum_mul_sum]
     set d1:ℤ:=((x1:ZMod p).val:ℤ)+((x2:ZMod p).val:ℤ) - ((x3:ZMod p).val:ℤ)-((x4:ZMod p).val:ℤ)
     set d2:ℤ:=(((x1⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ) +(((x2⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ) - (((x3⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ) - (((x4⁻¹:(ZMod p)ˣ):ZMod p).val:ℤ)
     have hb:∑ b:ZMod p,eUnit p ((b.val:ℤ)*d1) =
         if (p:ℤ)∣d1 then (p:ℂ) else 0:=by
       simp_rw [mul_comm _ d1];exact sum_eUnit_zmod d1
     have ha:∑ a:ZMod p,eUnit p ((a.val:ℤ)*d2) =
         if (p:ℤ)∣d2 then (p:ℂ) else 0:=by
       simp_rw [mul_comm _ d2];exact sum_eUnit_zmod d2
     rw [hb,ha]
     have hd1:(p:ℤ)∣d1 ↔(x1:ZMod p)+(x2:ZMod p)=(x3:ZMod p)+(x4:ZMod p):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp only [d1,Int.cast_sub,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
       constructor <;> intro h
       · linear_combination h
       · linear_combination h
     have hd2:(p:ℤ)∣d2 ↔((x1⁻¹:(ZMod p)ˣ):ZMod p)+((x2⁻¹:(ZMod p)ˣ):ZMod p) =((x3⁻¹:(ZMod p)ˣ):ZMod p)+((x4⁻¹:(ZMod p)ˣ):ZMod p):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp only [d2,Int.cast_sub,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
       constructor <;> intro h
       · linear_combination h
       · linear_combination h
     by_cases h1:(p:ℤ)∣d1 <;> by_cases h2:(p:ℤ)∣d2
     · rw [if_pos h1,if_pos h2,if_pos ⟨hd1.mp h1,hd2.mp h2⟩]
     · rw [if_pos h1,if_neg h2,mul_zero,if_neg (fun h=>h2 (hd2.mpr h.2))]
     · rw [if_neg h1,if_pos h2,zero_mul,if_neg (fun h=>h1 (hd1.mpr h.1))]
     · rw [if_neg h1,if_neg h2,zero_mul,if_neg (fun h=>h1 (hd1.mpr h.1))]
   simp_rw [hinner]
   trans ∑ q:(ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
       if ((q.1:ZMod p)+(q.2.1:ZMod p)=(q.2.2.1:ZMod p)+(q.2.2.2:ZMod p)) ∧(((q.1⁻¹:(ZMod p)ˣ):ZMod p)+((q.2.1⁻¹:(ZMod p)ˣ):ZMod p) =((q.2.2.1⁻¹:(ZMod p)ˣ):ZMod p)+((q.2.2.2⁻¹:(ZMod p)ˣ):ZMod p))
       then (p:ℂ)*(p:ℂ) else 0
   · simp only [Fintype.sum_prod_type]
   · rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_comm]
 have hsumR:∑ b:ZMod p,∑ a:ZMod p,‖K b a‖^4=(p:ℝ)^2*(S4.card:ℝ):=by
   have h:=congrArg Complex.re hsumC
   have h1:(((p:ℂ)*(p:ℂ))*(S4.card:ℂ)) =(((p:ℝ)^2*(S4.card:ℝ):ℝ):ℂ):=by
     push_cast;ring
   rw [h1,Complex.ofReal_re,Complex.ofReal_re] at h;exact h
 have hcardS4:S4.card≤3*(p-1)^2:=by
   let negOne:(ZMod p)ˣ:=⟨-1,-1,by simp,by simp⟩
   let f1:(ZMod p)ˣ × (ZMod p)ˣ→(ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ :=fun ab=>(ab.1,negOne*ab.1,ab.2,negOne*ab.2)
   let f2:(ZMod p)ˣ × (ZMod p)ˣ→(ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ :=fun ab=>(ab.1,ab.2,ab.1,ab.2)
   let f3:(ZMod p)ˣ × (ZMod p)ˣ→(ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ :=fun ab=>(ab.1,ab.2,ab.2,ab.1)
   have hsub:S4⊆(univ.image f1∪univ.image f2)∪univ.image f3:=by
     intro q hq
     rcases q with ⟨x1,x2,x3,x4⟩
     simp only [S4,mem_filter,mem_univ,true_and] at hq
     rcases hq with ⟨hadd,hinv⟩
     rw [Finset.mem_union,Finset.mem_union]
     by_cases h0:(x1:ZMod p)+(x2:ZMod p)=0
     · left;left
       rw [Finset.mem_image]
       refine ⟨(x1,x3),mem_univ _,?_⟩
       simp only [f1,Prod.mk.injEq]
       refine ⟨trivial,?_,trivial,?_⟩
       · apply Units.ext
         simp only [Units.val_mul,negOne,neg_one_mul];linear_combination h0.symm
       · apply Units.ext
         simp only [Units.val_mul,negOne,neg_one_mul];linear_combination hadd-h0
     · have hprod:(x1:ZMod p)*(x2:ZMod p)=(x3:ZMod p)*(x4:ZMod p):=by
         have hx1:(x1:ZMod p)≠0:=x1.ne_zero
         have hx2:(x2:ZMod p)≠0:=x2.ne_zero
         have hx3:(x3:ZMod p)≠0:=x3.ne_zero
         have hx4:(x4:ZMod p)≠0:=x4.ne_zero
         have hinv':(x1:ZMod p)⁻¹+(x2:ZMod p)⁻¹ =(x3:ZMod p)⁻¹+(x4:ZMod p)⁻¹:=by simpa only [← ZMod.inv_coe_unit] using hinv
         have h1:(x1:ZMod p)⁻¹+(x2:ZMod p)⁻¹ =((x1:ZMod p)+(x2:ZMod p))/((x1:ZMod p)*(x2:ZMod p)):=by
           field_simp [hx1,hx2];ring
         have h2:(x3:ZMod p)⁻¹+(x4:ZMod p)⁻¹ =((x3:ZMod p)+(x4:ZMod p))/((x3:ZMod p)*(x4:ZMod p)):=by
           field_simp [hx3,hx4];ring
         rw [h1,h2,← hadd] at hinv'
         have h3:((x1:ZMod p)+(x2:ZMod p))*((x3:ZMod p)*(x4:ZMod p)) =((x1:ZMod p)+(x2:ZMod p))*((x1:ZMod p)*(x2:ZMod p)):=by
           have h12:(x1:ZMod p)*(x2:ZMod p)≠0:=mul_ne_zero hx1 hx2
           have h34:(x3:ZMod p)*(x4:ZMod p)≠0:=mul_ne_zero hx3 hx4
           exact (div_eq_div_iff h12 h34).mp hinv'
         exact (mul_left_cancel₀ h0 h3).symm
       have hquad:((x3:ZMod p)-(x1:ZMod p))*((x3:ZMod p)-(x2:ZMod p))=0:=by linear_combination -(x3:ZMod p)*hadd+hprod
       rcases mul_eq_zero.mp hquad with h31 | h32
       · left;right
         rw [Finset.mem_image]
         refine ⟨(x1,x2),mem_univ _,?_⟩
         simp only [f2,Prod.mk.injEq]
         have hx31:x3=x1:=Units.ext (sub_eq_zero.mp h31)
         have hx42:x4=x2:=by
           apply Units.ext
           rw [hx31] at hadd;linear_combination -hadd
         exact ⟨trivial,trivial,hx31.symm,hx42.symm⟩
       · right
         rw [Finset.mem_image]
         refine ⟨(x1,x2),mem_univ _,?_⟩
         simp only [f3,Prod.mk.injEq]
         have hx32:x3=x2:=Units.ext (sub_eq_zero.mp h32)
         have hx41:x4=x1:=by
           apply Units.ext
           rw [hx32] at hadd;linear_combination -hadd
         exact ⟨trivial,trivial,hx32.symm,hx41.symm⟩
   have hcard_u:Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ)=(p-1)^2:=by rw [Fintype.card_prod,ZMod.card_units,sq]
   calc S4.card
       ≤ ((univ.image f1∪univ.image f2)∪univ.image f3).card :=card_le_card hsub
     _≤(univ.image f1∪univ.image f2).card+(univ.image f3).card :=card_union_le _ _
     _≤(univ.image f1).card+(univ.image f2).card +(univ.image f3).card:=by
         gcongr
         exact card_union_le _ _
     _≤(univ:Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card +(univ:Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card +(univ:Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card:=by
         gcongr <;> exact card_image_le
     _=3*(p-1)^2:=by
         simp only [card_univ,hcard_u];ring
 rw [hsumR]
 have hcardS4R:(S4.card:ℝ)≤3*((p-1:ℕ):ℝ)^2:=by exact_mod_cast hcardS4
 nlinarith [sq_nonneg (p:ℝ)]
lemma kloosterman_prime_bound {p:ℕ} [Fact p.Prime] {u v:ℤ} (hu:¬ ((p:ℤ)∣u)) : ‖kloosterman p u v‖≤2*(p:ℝ)^((3:ℝ)/4):=by
 have hp:p.Prime:=Fact.out
 have hu_ne:(u:ZMod p)≠0:=by
   intro h0;exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h0)
 let u0:(ZMod p)ˣ:=Units.mk0 (u:ZMod p) hu_ne
 let a0:ZMod p:=(u0:ZMod p)*(v:ZMod p)
 have heq:kloosterman p u v=kloosterman p 1 (a0.val:ℤ):=by
   have h1:kloosterman p u v=kloosterman p (((u0:ZMod p).val:ℕ):ℤ)
       ((((v:ZMod p).val:ℕ):ℤ)):=by
     rw [kloosterman_eq_sum,kloosterman_eq_sum]
     refine sum_congr rfl fun x _=>?_
     apply eUnit_eq_of_zmod_eq hp.pos
     push_cast;simp only [ZMod.natCast_zmod_val];rfl
   rw [h1,kloosterman_prime_mul_unit u0 (v:ZMod p)]
 rw [heq]
 have hp1_pos:(0:ℝ)<((p-1:ℕ):ℝ):=by
   have:1≤p-1:=Nat.sub_pos_of_lt hp.one_lt
   exact_mod_cast this
 have hrow:∀ b:(ZMod p)ˣ,∑ a:ZMod p,‖kloosterman p (((b:ZMod p).val:ℕ):ℤ) (a.val:ℤ)‖^4 =∑ a:ZMod p,‖kloosterman p 1 (a.val:ℤ)‖^4:=by
   intro b;simp_rw [kloosterman_prime_mul_unit b]
   exact Equiv.sum_comp (Units.mulLeft b)
     (fun a:ZMod p=>‖kloosterman p 1 (a.val:ℤ)‖^4)
 have h1:((p-1:ℕ):ℝ)*‖kloosterman p 1 (a0.val:ℤ)‖^4 ≤ ∑ b:(ZMod p)ˣ,∑ a:ZMod p,‖kloosterman p (((b:ZMod p).val:ℕ):ℤ) (a.val:ℤ)‖^4:=by
   simp_rw [hrow];rw [sum_const,card_univ,ZMod.card_units,nsmul_eq_mul]
   apply mul_le_mul_of_nonneg_left _ hp1_pos.le
   exact single_le_sum (f:=fun a:ZMod p=>‖kloosterman p 1 (a.val:ℤ)‖^4)
     (fun a _=>by positivity) (mem_univ a0)
 have h2:∑ b:(ZMod p)ˣ,∑ a:ZMod p,‖kloosterman p (((b:ZMod p).val:ℕ):ℤ) (a.val:ℤ)‖^4 ≤ ∑ b:ZMod p,∑ a:ZMod p,‖kloosterman p (b.val:ℤ) (a.val:ℤ)‖^4:=by
   have himg:∑ b:(ZMod p)ˣ,∑ a:ZMod p,‖kloosterman p (((b:ZMod p).val:ℕ):ℤ) (a.val:ℤ)‖^4 =∑ b∈univ.image (Units.val:(ZMod p)ˣ→ZMod p),∑ a:ZMod p,‖kloosterman p (b.val:ℤ) (a.val:ℤ)‖^4:=by
     rw [sum_image]
     intro x _ y _ hxy;exact Units.ext hxy
   rw [himg]
   apply sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
   intro b _ _
   exact sum_nonneg fun a _=>by positivity
 have h3:=kloosterman_prime_fourth_moment (p:=p)
 have h4:((p-1:ℕ):ℝ)*‖kloosterman p 1 (a0.val:ℤ)‖^4 ≤ 3*(p:ℝ)^2*((p-1:ℕ):ℝ)^2:=by linarith
 have h5:‖kloosterman p 1 (a0.val:ℤ)‖^4≤3*(p:ℝ)^2*((p-1:ℕ):ℝ):=by
   have h4':((p-1:ℕ):ℝ)*‖kloosterman p 1 (a0.val:ℤ)‖^4 ≤ ((p-1:ℕ):ℝ)*(3*(p:ℝ)^2*((p-1:ℕ):ℝ)):=by linarith
   exact le_of_mul_le_mul_left h4' hp1_pos
 have hp_le:((p-1:ℕ):ℝ)≤(p:ℝ):=by exact_mod_cast Nat.sub_le p 1
 have hpow4:‖kloosterman p 1 (a0.val:ℤ)‖^4≤(2*(p:ℝ)^((3:ℝ)/4))^4:=by
   have hrhs:(2*(p:ℝ)^((3:ℝ)/4))^4=16*(p:ℝ)^3:=by
     rw [mul_pow,← rpow_natCast ((p:ℝ)^((3:ℝ)/4)) 4,← rpow_mul (Nat.cast_nonneg p)];norm_num
   rw [hrhs]
   have hp0:(0:ℝ)≤(p:ℝ):=Nat.cast_nonneg p
   have h5':3*(p:ℝ)^2*((p-1:ℕ):ℝ)≤3*(p:ℝ)^3:=by
     have:(p:ℝ)^2*((p-1:ℕ):ℝ)≤(p:ℝ)^2*(p:ℝ) :=mul_le_mul_of_nonneg_left hp_le (sq_nonneg _)
     linarith
   nlinarith [pow_nonneg hp0 3]
 exact le_of_pow_le_pow_left₀ (by norm_num:4≠0) (by positivity) hpow4
def zmodPrimePowUnitsEquiv {p r m:ℕ} (hp:p.Prime) (hr:0<r) : (ZMod (p^r))ˣ × ZMod (p^m) ≃ (ZMod (p^(r+m)))ˣ :=letI:NeZero (p^r):=⟨Nat.ne_of_gt (pow_pos hp.pos r)⟩
 letI:NeZero (p^m):=⟨Nat.ne_of_gt (pow_pos hp.pos m)⟩
 letI:NeZero (p^(r+m)):=⟨Nat.ne_of_gt (pow_pos hp.pos (r+m))⟩
 have hpow_mul:p^r*p^m=p^(r+m):=(pow_add p r m).symm
 have hto_lt:∀ (y:(ZMod (p^r))ˣ) (z:ZMod (p^m)),(y:ZMod (p^r)).val+p^r*z.val<p^(r+m):=by
   intro y z;rw [← hpow_mul]
   have hy:(y:ZMod (p^r)).val<p^r:=(y:ZMod (p^r)).val_lt
   have hz:z.val<p^m:=z.val_lt
   have hz1:z.val+1≤p^m:=hz
   nlinarith
 have hto_cop:∀ (y:(ZMod (p^r))ˣ) (z:ZMod (p^m)),Nat.Coprime ((y:ZMod (p^r)).val+p^r*z.val) (p^(r+m)):=by
   intro y z
   have hr0:0<r+m:=by omega
   rw [Nat.coprime_pow_right_iff hr0,Nat.coprime_comm,hp.coprime_iff_not_dvd]
   intro hdvd
   have hpr:p∣p^r:=dvd_pow_self p (Nat.ne_of_gt hr)
   have hpy:p∣(y:ZMod (p^r)).val :=(Nat.dvd_add_left (dvd_mul_of_dvd_left hpr z.val)).mp hdvd
   have hcop_y:Nat.Coprime (y:ZMod (p^r)).val (p^r):=ZMod.val_coe_unit_coprime y
   rw [Nat.coprime_pow_right_iff hr,Nat.coprime_comm,hp.coprime_iff_not_dvd] at hcop_y;exact hcop_y hpy
 { toFun:=fun yz=>ZMod.unitOfCoprime ((yz.1:ZMod (p^r)).val+p^r*yz.2.val)
     (hto_cop yz.1 yz.2)
   invFun:=fun x =>
     (ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right r m)) x,(((x:ZMod (p^(r+m))).val/p^r:ℕ):ZMod (p^m)))
   left_inv:=by
     rintro ⟨y,z⟩
     ext
     · change (((ZMod.unitOfCoprime ((y:ZMod (p^r)).val+p^r*z.val) (hto_cop y z):(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))).cast:ZMod (p^r)) =(y:ZMod (p^r))
       rw [ZMod.coe_unitOfCoprime,ZMod.cast_natCast (pow_dvd_pow p (Nat.le_add_right r m))];simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero]
     · simp only [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt (hto_lt y z)]
       rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos r),Nat.div_eq_of_lt (y:ZMod (p^r)).val_lt,zero_add,ZMod.natCast_zmod_val]
   right_inv:=by
     intro x
     apply Units.ext
     simp only [ZMod.coe_unitOfCoprime]
     have h1:((ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right r m)) x:(ZMod (p^r))ˣ) : ZMod (p^r)).val=(x:ZMod (p^(r+m))).val % p^r:=by
       rw [ZMod.unitsMap_val]
       conv_lhs=>rw [← ZMod.natCast_zmod_val (x:ZMod (p^(r+m)))]
       rw [ZMod.cast_natCast (pow_dvd_pow p (Nat.le_add_right r m)),ZMod.val_natCast]
     have h2:(((((x:ZMod (p^(r+m))).val/p^r:ℕ):ZMod (p^m)).val)) =(x:ZMod (p^(r+m))).val/p^r:=by
       apply ZMod.val_natCast_of_lt
       have hx:(x:ZMod (p^(r+m))).val<p^r*p^m:=hpow_mul.symm ▸
         (x:ZMod (p^(r+m))).val_lt
       exact Nat.div_lt_of_lt_mul hx
     rw [h1,h2,Nat.mod_add_div,ZMod.natCast_zmod_val] }
lemma zmodPrimePowUnitsEquiv_val {p r m:ℕ} (hp:p.Prime) (hr:0<r) (y:(ZMod (p^r))ˣ) (z:ZMod (p^m)) : ((zmodPrimePowUnitsEquiv hp hr (y,z):(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))).val =(y:ZMod (p^r)).val+p^r*z.val:=by
 have:NeZero (p^r):=⟨Nat.ne_of_gt (pow_pos hp.pos r)⟩
 have:NeZero (p^m):=⟨Nat.ne_of_gt (pow_pos hp.pos m)⟩
 have:NeZero (p^(r+m)):=⟨Nat.ne_of_gt (pow_pos hp.pos (r+m))⟩
 have hlt:(y:ZMod (p^r)).val+p^r*z.val<p^(r+m):=by
   rw [pow_add]
   have hy:(y:ZMod (p^r)).val<p^r:=(y:ZMod (p^r)).val_lt
   have hz:z.val+1≤p^m:=z.val_lt
   nlinarith
 simp only [zmodPrimePowUnitsEquiv,Equiv.coe_fn_mk,ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hlt]
lemma zmodPrimePowUnitsEquiv_unitsMap {p r m:ℕ} (hp:p.Prime) (hr:0<r) (y:(ZMod (p^r))ˣ) (z:ZMod (p^m)) : ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right r m)) (zmodPrimePowUnitsEquiv hp hr (y,z))=y:=by
 have h:=(zmodPrimePowUnitsEquiv hp hr).left_inv (y,z)
 exact congrArg Prod.fst h
lemma kloosterman_prime_pow_dvd_add {p m e:ℕ} [Fact p.Prime] (hm:0< m) (u' v':ℤ) : kloosterman (p^(m+e)) (((p^e:ℕ):ℤ)*u') (((p^e:ℕ):ℤ)*v') =((p^e:ℕ):ℂ)*kloosterman (p^m) u' v':=by
 have hp:p.Prime:=Fact.out
 rw [kloosterman_eq_sum,kloosterman_eq_sum]
 trans ∑ yz:(ZMod (p^m))ˣ × ZMod (p^e),eUnit (p^m) (u'*((yz.1:ZMod (p^m)).val:ℤ) +v'*(((yz.1⁻¹:(ZMod (p^m))ˣ):ZMod (p^m)).val:ℤ))
 · refine Fintype.sum_equiv (zmodPrimePowUnitsEquiv hp hm).symm _ _ ?_
   intro x
   set yz:=(zmodPrimePowUnitsEquiv hp hm).symm x
   have hx_eq:zmodPrimePowUnitsEquiv hp hm yz=x :=(zmodPrimePowUnitsEquiv hp hm).apply_symm_apply x
   have hmap:ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right m e)) x=yz.1:=by
     rw [← hx_eq];exact zmodPrimePowUnitsEquiv_unitsMap hp hm yz.1 yz.2
   have hmap_inv:ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right m e)) x⁻¹=yz.1⁻¹:=by rw [map_inv,hmap]
   have hcast:∀ w:(ZMod (p^(m+e)))ˣ,(((w:ZMod (p^(m+e))).val:ℕ):ZMod (p^m)) =((ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right m e)) w:(ZMod (p^m))ˣ) : ZMod (p^m)):=by
     intro w;rw [ZMod.unitsMap_val]
     conv_rhs=>rw [← ZMod.natCast_zmod_val (w:ZMod (p^(m+e)))]
     rw [ZMod.cast_natCast (pow_dvd_pow p (Nat.le_add_right m e))]
   have hpow:p^(m+e)=p^e*p^m:=by rw [pow_add,mul_comm]
   have hfactor : ((p^e:ℕ):ℤ)*u'*((x:ZMod (p^(m+e))).val:ℤ) +((p^e:ℕ):ℤ)*v'*(((x⁻¹:(ZMod (p^(m+e)))ˣ):ZMod (p^(m+e))).val:ℤ) =((p^e:ℕ):ℤ)*(u'*((x:ZMod (p^(m+e))).val:ℤ) +v'*(((x⁻¹:(ZMod (p^(m+e)))ˣ):ZMod (p^(m+e))).val:ℤ)):=by ring
   rw [hfactor]
   trans eUnit (p^e*p^m) (((p^e:ℕ):ℤ)*(u'*((x:ZMod (p^(m+e))).val:ℤ) +v'*(((x⁻¹:(ZMod (p^(m+e)))ˣ):ZMod (p^(m+e))).val:ℤ)))
   · exact congrArg (fun n=>eUnit n _) hpow
   rw [eUnit_mul_cancel (pow_pos hp.pos e)]
   apply eUnit_eq_of_zmod_eq (pow_pos hp.pos m)
   push_cast;rw [hcast x,hcast x⁻¹,hmap,hmap_inv,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
 · rw [Fintype.sum_prod_type]
   simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum]
lemma kloosterman_prime_pow_dvd {p k e:ℕ} [Fact p.Prime] (he:e<k) (u' v':ℤ) : kloosterman (p^k) (((p^e:ℕ):ℤ)*u') (((p^e:ℕ):ℤ)*v') =((p^e:ℕ):ℂ)*kloosterman (p^(k-e)) u' v':=by
 have hm:0<k-e:=Nat.sub_pos_of_lt he
 have hmk:k-e+e=k:=Nat.sub_add_cancel he.le
 generalize hm_eq:k-e=m at hm hmk ⊢
 subst hmk;exact kloosterman_prime_pow_dvd_add hm (e:=e) u' v'
lemma card_sq_eq_one_zmod_prime_pow {p m:ℕ} (hp:p.Prime) (hm:0< m) [NeZero (p^m)] : ((univ:Finset (ZMod (p^m))ˣ).filter (fun (t:(ZMod (p^m))ˣ)=>((t:ZMod (p^m))^2)=1)).card≤4:=by
 set F:=(univ:Finset (ZMod (p^m))ˣ).filter
   (fun (t:(ZMod (p^m))ˣ)=>((t:ZMod (p^m))^2)=1)
 rcases eq_or_ne p 2 with rfl | hp2
 · by_cases hm1:m=1
   · subst hm1
     calc F.card≤(univ:Finset (ZMod (2^1))ˣ).card:=card_le_card (filter_subset _ _)
       _=Fintype.card (ZMod (2^1))ˣ:=card_univ
       _≤Fintype.card (ZMod (2^1)) :=Fintype.card_le_of_injective Units.val Units.val_injective
       _=2:=by rw [ZMod.card];norm_num
       _≤4:=by norm_num
   · have hm2:2≤ m:=by omega
     set M:=2^(m-1)
     have h2M:2*M=2^m:=by
       cases m with
       | zero=>omega
       | succ k=>simp [M,pow_succ']
     have hM_pos:0<M:=pow_pos zero_lt_two (m-1)
     let S:Finset ℕ:={1,1+M,M-1,2*M-1}
     have hsub:F.image (fun t:(ZMod (2^m))ˣ=>(t:ZMod (2^m)).val)⊆S:=by
       intro a ha
       rcases Finset.mem_image.mp ha with ⟨t,ht,rfl⟩
       have ht_sq:((t:ZMod (2^m))^2)=1:=(mem_filter.mp ht).2
       set a:=(t:ZMod (2^m)).val
       have ha_lt:a<2*M:=h2M.symm ▸ (t:ZMod (2^m)).val_lt
       have ha_cop:Nat.Coprime a (2^m):=ZMod.val_coe_unit_coprime t
       have ha_odd:a % 2=1:=by
         rw [Nat.coprime_pow_right_iff hm,Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd] at ha_cop;omega
       have ha1:1≤a:=by omega
       have hdvd_int:((2^m:ℕ):ℤ)∣(((a-1)*(a+1):ℕ):ℤ):=by
         rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
         have h1:(((a-1)*(a+1):ℕ):ℤ)=(a:ℤ)^2-1:=by
           push_cast [ha1];ring
         rw [h1];push_cast;rw [ZMod.natCast_zmod_val,ht_sq,sub_self]
       have hdvd:2*M∣(a-1)*(a+1):=by
         rw [h2M];exact Int.natCast_dvd_natCast.mp hdvd_int
       have hmod4:a % 4=1∨a % 4=3:=by omega
       simp only [S,Finset.mem_insert,Finset.mem_singleton]
       rcases hmod4 with h1 | h3
       · set c:=(a+1)/2
         have hc_eq:a+1=2*c:=by omega
         have hc_odd:¬ 2∣c:=by omega
         have hcop_Mc:Nat.Coprime M c:=by
           rw [Nat.coprime_pow_left_iff (by omega:0< m-1),Nat.prime_two.coprime_iff_not_dvd]
           exact hc_odd
         have hM_dvd_mul:M∣(a-1)*c:=by
           have h':2*M∣2*((a-1)*c):=by
             rw [show 2*((a-1)*c)=(a-1)*(2*c) by ring,← hc_eq]
             exact hdvd
           exact Nat.dvd_of_mul_dvd_mul_left zero_lt_two h'
         have hM_dvd:M∣a-1:=hcop_Mc.dvd_of_dvd_mul_right hM_dvd_mul
         rcases hM_dvd with ⟨k,hk⟩
         have ha_eq:a=M*k+1:=by omega
         have hk_lt:k<2:=by nlinarith
         rcases (show k=0∨k=1 by omega) with rfl | rfl
         · left;omega
         · right;left;omega
       · set c:=(a-1)/2
         have hc_eq:a-1=2*c:=by omega
         have hc_odd:¬ 2∣c:=by omega
         have hcop_Mc:Nat.Coprime M c:=by
           rw [Nat.coprime_pow_left_iff (by omega:0< m-1),Nat.prime_two.coprime_iff_not_dvd]
           exact hc_odd
         have hM_dvd_mul:M∣c*(a+1):=by
           have h':2*M∣2*(c*(a+1)):=by
             rw [show 2*(c*(a+1))=(2*c)*(a+1) by ring,← hc_eq]
             exact hdvd
           exact Nat.dvd_of_mul_dvd_mul_left zero_lt_two h'
         have hM_dvd:M∣a+1:=hcop_Mc.dvd_of_dvd_mul_left hM_dvd_mul
         rcases hM_dvd with ⟨k,hk⟩
         have hk_le:k≤2:=by nlinarith
         have hk_pos:1≤k:=by nlinarith
         rcases (show k=1∨k=2 by omega) with rfl | rfl
         · right;right;left;omega
         · right;right;right;omega
     have hinj:Function.Injective (fun t:(ZMod (2^m))ˣ=>(t:ZMod (2^m)).val) :=(ZMod.val_injective (2^m)).comp Units.val_injective
     calc F.card
         = (F.image (fun t:(ZMod (2^m))ˣ=>(t:ZMod (2^m)).val)).card :=(card_image_of_injective F hinj).symm
       _≤S.card:=card_le_card hsub
       _≤4:=by
           refine le_trans (card_insert_le _ _) ?_
           refine Nat.succ_le_succ (le_trans (card_insert_le _ _) ?_)
           refine Nat.succ_le_succ (le_trans (card_insert_le _ _) ?_)
           simp
 · let S:Finset (ZMod (p^m)):={1,-1}
   have hsub:F.image (Units.val:(ZMod (p^m))ˣ→ZMod (p^m))⊆S:=by
     intro x hx
     rcases Finset.mem_image.mp hx with ⟨t,ht,rfl⟩
     have ht_sq:((t:ZMod (p^m))^2)=1:=(mem_filter.mp ht).2
     set a:=(t:ZMod (p^m)).val
     have hdvd:((p^m:ℕ):ℤ)∣((a:ℤ)-1)*((a:ℤ)+1):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
       have h1:((a:ℤ)-1)*((a:ℤ)+1)=(a:ℤ)^2-1:=by ring
       rw [h1];push_cast;rw [ZMod.natCast_zmod_val,ht_sq,sub_self]
     have hcop_of_not_dvd:∀ z:ℤ,¬ ((p:ℤ)∣z)→IsCoprime ((p^m:ℕ):ℤ) z:=by
       intro z hz;rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_pow_left_iff hm,hp.coprime_iff_not_dvd]
       intro h;exact hz (Int.natCast_dvd.mpr h)
     simp only [S,Finset.mem_insert,Finset.mem_singleton]
     by_cases hp1:(p:ℤ)∣((a:ℤ)-1)
     · have hp2':¬ ((p:ℤ)∣((a:ℤ)+1)):=by
         intro h2
         have hdiff:(p:ℤ)∣2:=by
           have:=dvd_sub h2 hp1
           rwa [show (a:ℤ)+1-((a:ℤ)-1)=2 by ring] at this
         have hnat:p∣2:=Int.natCast_dvd_natCast.mp hdiff
         exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hnat)
       have hdvd1:((p^m:ℕ):ℤ)∣((a:ℤ)-1) :=(hcop_of_not_dvd _ hp2').dvd_of_dvd_mul_right hdvd
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd1;push_cast at hdvd1;rw [ZMod.natCast_zmod_val] at hdvd1
       left
       exact sub_eq_zero.mp hdvd1
     · have hdvd2:((p^m:ℕ):ℤ)∣((a:ℤ)+1) :=(hcop_of_not_dvd _ hp1).dvd_of_dvd_mul_left hdvd
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd2;push_cast at hdvd2;rw [ZMod.natCast_zmod_val] at hdvd2
       right
       exact eq_neg_of_add_eq_zero_left hdvd2
   calc F.card
       = (F.image (Units.val:(ZMod (p^m))ˣ→ZMod (p^m))).card :=(card_image_of_injective F Units.val_injective).symm
     _≤S.card:=card_le_card hsub
     _≤2:=by
         refine le_trans (card_insert_le _ _) ?_
         simp
     _≤4:=by norm_num
lemma card_sq_eq_in_zmod_prime_pow_units {p m:ℕ} (hp:p.Prime) (hm:0< m) [NeZero (p^m)] (w:ZMod (p^m)) : ((univ:Finset (ZMod (p^m))ˣ).filter (fun (y:(ZMod (p^m))ˣ)=>((y:ZMod (p^m))^2)=w)).card≤4:=by
 set F:=(univ:Finset (ZMod (p^m))ˣ).filter
   (fun (y:(ZMod (p^m))ˣ)=>((y:ZMod (p^m))^2)=w)
 by_cases hne:F.Nonempty
 · rcases hne with ⟨y0,hy0⟩
   have hy0_sq:((y0:ZMod (p^m))^2)=w:=(mem_filter.mp hy0).2
   set F1:=(univ:Finset (ZMod (p^m))ˣ).filter
     (fun (t:(ZMod (p^m))ˣ)=>((t:ZMod (p^m))^2)=1)
   have hsub:F.image (fun y=>y*y0⁻¹)⊆F1:=by
     intro t ht
     rcases Finset.mem_image.mp ht with ⟨y,hy,rfl⟩
     have hy_sq:((y:ZMod (p^m))^2)=w:=(mem_filter.mp hy).2
     simp only [F1,mem_filter,mem_univ,true_and];rw [Units.val_mul,mul_pow,hy_sq,← hy0_sq,← mul_pow,← Units.val_mul,mul_inv_cancel,Units.val_one,one_pow]
   have hinj:Function.Injective (fun y:(ZMod (p^m))ˣ=>y*y0⁻¹) :=mul_left_injective y0⁻¹
   calc F.card
       = (F.image (fun y=>y*y0⁻¹)).card:=(card_image_of_injective F hinj).symm
     _≤F1.card:=card_le_card hsub
     _≤4:=card_sq_eq_one_zmod_prime_pow hp hm
 · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
   exact Nat.zero_le 4
lemma kloosterman_prime_pow_salie {p r m:ℕ} [Fact p.Prime] (hm:0< m) (hmr:m≤r) {u v:ℤ} (hu:¬ ((p:ℤ)∣u)) : ‖kloosterman (p^(r+m)) u v‖≤4*(p:ℝ)^r:=by
 have hp:p.Prime:=Fact.out
 have hr:0<r:=lt_of_lt_of_le hm hmr
 have hpr_pos:0<p^r:=pow_pos hp.pos r
 have hprm_pos:0<p^(r+m):=pow_pos hp.pos (r+m)
 have hpr2_zero:((p^r:ℕ):ZMod (p^(r+m)))^2=0:=by
   rw [← Nat.cast_pow,← pow_mul,ZMod.natCast_eq_zero_iff]
   exact pow_dvd_pow p (by omega)
 have hu_cop:Nat.Coprime (u:ZMod (p^m)).val (p^m):=by
   rw [Nat.coprime_pow_right_iff hm,Nat.coprime_comm,hp.coprime_iff_not_dvd]
   intro hpv
   have hdvd_diff:((p^m:ℕ):ℤ)∣((u:ZMod (p^m)).val:ℤ)-u:=by
     rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp
   have hpm_dvd:(p:ℤ)∣((p^m:ℕ):ℤ):=by
     exact_mod_cast dvd_pow_self p (Nat.ne_of_gt hm)
   have hp_diff:(p:ℤ)∣((u:ZMod (p^m)).val:ℤ)-u:=dvd_trans hpm_dvd hdvd_diff
   have hp_val:(p:ℤ)∣((u:ZMod (p^m)).val:ℤ):=by exact_mod_cast hpv
   have hpu:(p:ℤ)∣u:=by
     have:=dvd_sub hp_val hp_diff
     rwa [show ((u:ZMod (p^m)).val:ℤ)-(((u:ZMod (p^m)).val:ℤ)-u)=u by ring] at this
   exact hu hpu
 let u_m:(ZMod (p^m))ˣ:=ZMod.unitOfCoprime (u:ZMod (p^m)).val hu_cop
 have hu_m_val:(u_m:ZMod (p^m))=(u:ZMod (p^m)):=by simp [u_m,ZMod.coe_unitOfCoprime]
 let w:ZMod (p^m):=((u_m⁻¹:(ZMod (p^m))ˣ):ZMod (p^m))*(v:ZMod (p^m))
 let ψ:=zmodPrimePowUnitsEquiv hp hr (m:=m)
 rw [kloosterman_eq_sum];rw [← Equiv.sum_comp ψ];rw [Fintype.sum_prod_type]
 have hinner:∀ y:(ZMod (p^r))ˣ,‖∑ z:ZMod (p^m),eUnit (p^(r+m)) (u*((ψ (y,z):ZMod (p^(r+m))).val:ℤ) +v*((((ψ (y,z))⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))).val:ℤ))‖ ≤
       if (((ZMod.unitsMap (pow_dvd_pow p hmr) y:(ZMod (p^m))ˣ):ZMod (p^m))^2)=w
       then ((p^m:ℕ):ℝ) else 0:=by
   intro y
   set y0:(ZMod (p^(r+m)))ˣ:=ψ (y,0)
   have hy0_val:(y0:ZMod (p^(r+m))).val=(y:ZMod (p^r)).val:=by simpa [y0,ψ] using zmodPrimePowUnitsEquiv_val hp hr y (0:ZMod (p^m))
   set Ay:ℤ:=u-v*((((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))).val:ℕ):ℤ)^2
   have hterm:∀ z:ZMod (p^m),eUnit (p^(r+m)) (u*((ψ (y,z):ZMod (p^(r+m))).val:ℤ) +v*((((ψ (y,z))⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))).val:ℤ)) =eUnit (p^(r+m)) (u*((y0:ZMod (p^(r+m))).val:ℤ) +v*(((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))).val:ℤ)) *eUnit (p^m) (Ay*(z.val:ℤ)):=by
     intro z
     set x:(ZMod (p^(r+m)))ˣ:=ψ (y,z)
     have hx_val:(x:ZMod (p^(r+m))) =(y0:ZMod (p^(r+m)))+((p^r:ℕ):ZMod (p^(r+m)))*(z.val:ZMod (p^(r+m))):=by
       have hv:(x:ZMod (p^(r+m))).val=(y0:ZMod (p^(r+m))).val+p^r*z.val:=by
         rw [hy0_val];exact zmodPrimePowUnitsEquiv_val hp hr y z
       have hcast:=congrArg (fun n:ℕ=>(n:ZMod (p^(r+m)))) hv
       simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] using hcast
     have hx_inv:((x⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))) =((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))) - ((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m)))^2 *((p^r:ℕ):ZMod (p^(r+m)))*(z.val:ZMod (p^(r+m))):=by
       set cand:ZMod (p^(r+m)) :=((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))) - ((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m)))^2 *((p^r:ℕ):ZMod (p^(r+m)))*(z.val:ZMod (p^(r+m)))
       have hy0_mul:(y0:ZMod (p^(r+m))) *((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m)))=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
       have hmul_one:(x:ZMod (p^(r+m)))*cand=1:=by
         rw [hx_val];linear_combination (1-((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))) *((p^r:ℕ):ZMod (p^(r+m)))*(z.val:ZMod (p^(r+m))))*hy0_mul - ((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m)))^2 *(z.val:ZMod (p^(r+m)))^2*hpr2_zero
       calc ((x⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m)))
           = ((x⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))) *((x:ZMod (p^(r+m)))*cand):=by rw [hmul_one,mul_one]
         _=(((x⁻¹*x:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))))*cand:=by rw [Units.val_mul,mul_assoc]
         _=cand:=by rw [inv_mul_cancel,Units.val_one,one_mul]
     have hscale:eUnit (p^m) (Ay*(z.val:ℤ)) =eUnit (p^(r+m)) (((p^r:ℕ):ℤ)*(Ay*(z.val:ℤ))):=by
       rw [← eUnit_mul_cancel hpr_pos];exact congrArg (fun n=>eUnit n _) (pow_add p r m).symm
     rw [hscale,← eUnit_add]
     apply eUnit_eq_of_zmod_eq hprm_pos
     push_cast;simp only [ZMod.natCast_zmod_val,Ay];push_cast;simp only [ZMod.natCast_zmod_val];rw [hx_val,hx_inv,Nat.cast_pow];ring
   simp_rw [hterm];rw [← mul_sum,sum_eUnit_zmod,norm_mul,norm_eUnit,one_mul]
   by_cases hAy:((p^m:ℕ):ℤ)∣Ay
   · have hsq:(((ZMod.unitsMap (pow_dvd_pow p hmr) y:(ZMod (p^m))ˣ):ZMod (p^m))^2)=w:=by
       set y_m:(ZMod (p^m))ˣ:=ZMod.unitsMap (pow_dvd_pow p hmr) y
       have hmap_y0:ZMod.unitsMap (pow_dvd_pow p (by omega:m≤r+m)) y0=y_m:=by
         apply Units.ext
         rw [ZMod.unitsMap_val,ZMod.unitsMap_val]
         conv_lhs=>rw [← ZMod.natCast_zmod_val (y0:ZMod (p^(r+m))),hy0_val]
         conv_rhs=>rw [← ZMod.natCast_zmod_val (y:ZMod (p^r))]
         rw [ZMod.cast_natCast (pow_dvd_pow p (by omega:m≤r+m)),ZMod.cast_natCast (pow_dvd_pow p hmr)]
       have hmap_y0_inv:(((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))).val:ZMod (p^m)) =((y_m⁻¹:(ZMod (p^m))ˣ):ZMod (p^m)):=by
         have h1:ZMod.unitsMap (pow_dvd_pow p (by omega:m≤r+m)) y0⁻¹=y_m⁻¹:=by rw [map_inv,hmap_y0]
         have h2:=congrArg Units.val h1
         rw [ZMod.unitsMap_val] at h2
         conv_lhs at h2=>rw [← ZMod.natCast_zmod_val ((y0⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m)))]
         rwa [ZMod.cast_natCast (pow_dvd_pow p (by omega:m≤r+m))] at h2
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hAy;simp only [Ay,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,hmap_y0_inv] at hAy
       have hym_mul:(y_m:ZMod (p^m))*((y_m⁻¹:(ZMod (p^m))ˣ):ZMod (p^m))=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
       have hum_mul:(u_m:ZMod (p^m))*((u_m⁻¹:(ZMod (p^m))ˣ):ZMod (p^m))=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
       rw [← hu_m_val] at hAy
       have hstep1:(u_m:ZMod (p^m))*(y_m:ZMod (p^m))^2=(v:ZMod (p^m)):=by linear_combination (y_m:ZMod (p^m))^2*hAy +(v:ZMod (p^m))*((y_m:ZMod (p^m))*((y_m⁻¹:(ZMod (p^m))ˣ):ZMod (p^m))+1)*hym_mul
       simp only [w];linear_combination ((u_m⁻¹:(ZMod (p^m))ˣ):ZMod (p^m))*hstep1 - (y_m:ZMod (p^m))^2*hum_mul
     rw [if_pos hAy,if_pos hsq,Complex.norm_natCast]
   · rw [if_neg hAy,norm_zero]
     split_ifs <;> positivity
 set F:Finset (ZMod (p^r))ˣ:=univ.filter (fun y =>(((ZMod.unitsMap (pow_dvd_pow p hmr) y:(ZMod (p^m))ˣ):ZMod (p^m))^2)=w)
 set G:Finset (ZMod (p^m))ˣ:=univ.filter (fun y1=>((y1:ZMod (p^m))^2)=w)
 have hF_le:F.card≤G.card*p^(r-m):=by
   let ι:(ZMod (p^r))ˣ→(ZMod (p^m))ˣ × ℕ :=fun y=>(ZMod.unitsMap (pow_dvd_pow p hmr) y,(y:ZMod (p^r)).val/p^m)
   have hsub:F.image ι⊆G ×ˢ range (p^(r-m)):=by
     intro p0 hp0
     rcases Finset.mem_image.mp hp0 with ⟨y,hy,rfl⟩
     rw [mem_product,mem_range]
     refine ⟨?_,?_⟩
     · simp only [G,mem_filter,mem_univ,true_and]
       exact (mem_filter.mp hy).2
     · have hmul:p^m*p^(r-m)=p^r:=by
         rw [← pow_add,Nat.add_sub_of_le hmr]
       have hy_lt:(y:ZMod (p^r)).val<p^m*p^(r-m):=hmul.symm ▸ (y:ZMod (p^r)).val_lt
       exact Nat.div_lt_of_lt_mul hy_lt
   have hinj:Function.Injective ι:=by
     intro y1 y2 h
     have h1:ZMod.unitsMap (pow_dvd_pow p hmr) y1=ZMod.unitsMap (pow_dvd_pow p hmr) y2 :=
       congrArg Prod.fst h
     have h2:(y1:ZMod (p^r)).val/p^m=(y2:ZMod (p^r)).val/p^m :=
       congrArg Prod.snd h
     have hmod:∀ y:(ZMod (p^r))ˣ,((ZMod.unitsMap (pow_dvd_pow p hmr) y:(ZMod (p^m))ˣ):ZMod (p^m)).val =(y:ZMod (p^r)).val % p^m:=by
       intro y;rw [ZMod.unitsMap_val]
       conv_lhs=>rw [← ZMod.natCast_zmod_val (y:ZMod (p^r))]
       rw [ZMod.cast_natCast (pow_dvd_pow p hmr),ZMod.val_natCast]
     have h1':(y1:ZMod (p^r)).val % p^m=(y2:ZMod (p^r)).val % p^m:=by rw [← hmod y1,← hmod y2,h1]
     apply Units.ext
     apply ZMod.val_injective
     rw [← Nat.mod_add_div (y1:ZMod (p^r)).val (p^m),← Nat.mod_add_div (y2:ZMod (p^r)).val (p^m),h1',h2]
   calc F.card
       = (F.image ι).card:=(card_image_of_injective F hinj).symm
     _≤(G ×ˢ range (p^(r-m))).card:=card_le_card hsub
     _=G.card*p^(r-m):=by rw [card_product,card_range]
 have hG_le:G.card≤4:=card_sq_eq_in_zmod_prime_pow_units hp hm w
 calc ‖∑ y:(ZMod (p^r))ˣ,∑ z:ZMod (p^m),
         eUnit (p^(r+m)) (u*((ψ (y,z):ZMod (p^(r+m))).val:ℤ) +v*((((ψ (y,z))⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))).val:ℤ))‖
     ≤ ∑ y:(ZMod (p^r))ˣ,‖∑ z:ZMod (p^m),eUnit (p^(r+m)) (u*((ψ (y,z):ZMod (p^(r+m))).val:ℤ) +v*((((ψ (y,z))⁻¹:(ZMod (p^(r+m)))ˣ):ZMod (p^(r+m))).val:ℤ))‖ :=norm_sum_le _ _
   _≤∑ y:(ZMod (p^r))ˣ,
         if (((ZMod.unitsMap (pow_dvd_pow p hmr) y:(ZMod (p^m))ˣ):ZMod (p^m))^2)=w
         then ((p^m:ℕ):ℝ) else 0:=sum_le_sum fun y _=>hinner y
   _=(F.card:ℝ)*((p^m:ℕ):ℝ):=by rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
   _≤((4*p^(r-m):ℕ):ℝ)*((p^m:ℕ):ℝ):=by
       gcongr
       exact_mod_cast le_trans hF_le (Nat.mul_le_mul_right _ hG_le)
   _=4*(p:ℝ)^r:=by
       have hmul:p^(r-m)*p^m=p^r:=by rw [← pow_add,Nat.sub_add_cancel hmr]
       push_cast;rw [mul_assoc,← pow_add,Nat.sub_add_cancel hmr]
lemma kloosterman_prime_pow_coprime_bound {p k:ℕ} [Fact p.Prime] (hk:2≤k) {u v:ℤ} (hu:¬ ((p:ℤ)∣u)) : ‖kloosterman (p^k) u v‖≤4*((p^k:ℕ):ℝ)^((3:ℝ)/4):=by
 have hp:p.Prime:=Fact.out
 set m:=k/2
 set r:=k-m
 have hm:0< m:=by omega
 have hmr:m≤r:=by omega
 have hrm:r+m=k:=by omega
 have h4r:4*r≤3*k:=by omega
 have hsalie:‖kloosterman (p^k) u v‖≤4*(p:ℝ)^r:=by
   have h:=kloosterman_prime_pow_salie (p:=p) hm hmr (v:=v) hu
   revert h
   generalize hrm_eq:r+m=n at hrm
   subst hrm;exact id
 have hp1:(1:ℝ)≤(p:ℝ):=by exact_mod_cast hp.one_lt.le
 have hrpow:(p:ℝ)^r≤((p^k:ℕ):ℝ)^((3:ℝ)/4):=by
   rw [Nat.cast_pow,← rpow_natCast (p:ℝ) k,← rpow_natCast (p:ℝ) r,← rpow_mul (Nat.cast_nonneg p)]
   apply rpow_le_rpow_of_exponent_le hp1
   have h4rR:(4:ℝ)*(r:ℝ)≤(3:ℝ)*(k:ℝ):=by exact_mod_cast h4r
   linarith
 linarith
lemma kloosterman_prime_pow_bound {p k:ℕ} [Fact p.Prime] (hk:0<k) (u v:ℤ) : ‖kloosterman (p^k) u v‖ ≤ 4*(Nat.gcd (Int.gcd u ((p^k:ℕ):ℤ)) (Int.gcd v ((p^k:ℕ):ℤ)):ℝ)^((1:ℝ)/4) *((p^k:ℕ):ℝ)^((3:ℝ)/4):=by
 have hp:p.Prime:=Fact.out
 set g:=Nat.gcd (Int.gcd u ((p^k:ℕ):ℤ)) (Int.gcd v ((p^k:ℕ):ℤ))
 have hg_dvd_pk:g∣p^k:=by
   have h1:g∣Int.gcd u ((p^k:ℕ):ℤ):=Nat.gcd_dvd_left _ _
   have h2:Int.gcd u ((p^k:ℕ):ℤ)∣p^k:=by
     have:=Int.gcd_dvd_right u ((p^k:ℕ):ℤ)
     exact Int.natCast_dvd_natCast.mp this
   exact dvd_trans h1 h2
 rcases (Nat.dvd_prime_pow hp).mp hg_dvd_pk with ⟨e,he_le,hg_eq⟩
 by_cases hek:e=k
 · subst hek
   have hpk_pos:0<p^e:=pow_pos hp.pos e
   have htriv:=norm_kloosterman_le (q:=p^e) u v
   have hrpow:((p^e:ℕ):ℝ)^((1:ℝ)/4)*((p^e:ℕ):ℝ)^((3:ℝ)/4) =((p^e:ℕ):ℝ):=by
     rw [← rpow_add (by exact_mod_cast hpk_pos)]
     norm_num
   rw [hg_eq]
   have hpk_nonneg:(0:ℝ)≤((p^e:ℕ):ℝ):=Nat.cast_nonneg _
   nlinarith
 · have he_lt:e<k:=lt_of_le_of_ne he_le hek
   have hgu:((p^e:ℕ):ℤ)∣u:=by
     have h1:g∣Int.gcd u ((p^k:ℕ):ℤ):=Nat.gcd_dvd_left _ _
     rw [hg_eq] at h1;exact dvd_trans (Int.natCast_dvd_natCast.mpr h1) (Int.gcd_dvd_left u _)
   have hgv:((p^e:ℕ):ℤ)∣v:=by
     have h1:g∣Int.gcd v ((p^k:ℕ):ℤ):=Nat.gcd_dvd_right _ _
     rw [hg_eq] at h1;exact dvd_trans (Int.natCast_dvd_natCast.mpr h1) (Int.gcd_dvd_left v _)
   rcases hgu with ⟨u',rfl⟩
   rcases hgv with ⟨v',rfl⟩
   have hnot_both:¬ ((p:ℤ)∣u'∧(p:ℤ)∣v'):=by
     rintro ⟨hu',hv'⟩
     have hdvd_u:((p^(e+1):ℕ):ℤ)∣((p^e:ℕ):ℤ)*u':=by
       rw [pow_succ,Nat.cast_mul];exact mul_dvd_mul_left _ hu'
     have hdvd_v:((p^(e+1):ℕ):ℤ)∣((p^e:ℕ):ℤ)*v':=by
       rw [pow_succ,Nat.cast_mul];exact mul_dvd_mul_left _ hv'
     have hdvd_pk:p^(e+1)∣p^k:=pow_dvd_pow p he_lt
     have hdvd_g:p^(e+1)∣g:=by
       apply Nat.dvd_gcd
       · rw [Int.dvd_gcd_iff]
         exact ⟨hdvd_u,Int.natCast_dvd_natCast.mpr hdvd_pk⟩
       · rw [Int.dvd_gcd_iff]
         exact ⟨hdvd_v,Int.natCast_dvd_natCast.mpr hdvd_pk⟩
     rw [hg_eq] at hdvd_g
     have hle:p^(e+1)≤p^e:=Nat.le_of_dvd (pow_pos hp.pos e) hdvd_g
     have hlt:p^e<p^(e+1):=by
       rw [pow_succ];exact lt_mul_of_one_lt_right (pow_pos hp.pos e) hp.one_lt
     omega
   have hred_bound:‖kloosterman (p^(k-e)) u' v'‖ ≤ 4*((p^(k-e):ℕ):ℝ)^((3:ℝ)/4):=by
     have hcore:∀ a b:ℤ,¬ ((p:ℤ)∣a) → ‖kloosterman (p^(k-e)) a b‖≤4*((p^(k-e):ℕ):ℝ)^((3:ℝ)/4):=by
       intro a b ha
       by_cases h1:k-e=1
       · have hpb:=kloosterman_prime_bound (p:=p) (v:=b) ha
         have hp0:(0:ℝ)≤(p:ℝ)^((3:ℝ)/4):=by positivity
         rw [kloosterman_congr_mod (show p^(k-e)=p by rw [h1,pow_one]) a b,h1,pow_one]
         linarith
       · exact kloosterman_prime_pow_coprime_bound (by omega) ha
     by_cases hu':(p:ℤ)∣u'
     · have hv':¬ ((p:ℤ)∣v'):=fun hv'=>hnot_both ⟨hu',hv'⟩
       rw [kloosterman_comm];exact hcore v' u' hv'
     · exact hcore u' v' hu'
   rw [kloosterman_prime_pow_dvd he_lt u' v',norm_mul,Complex.norm_natCast]
   have hpe_pos:(0:ℝ)<((p^e:ℕ):ℝ):=by exact_mod_cast pow_pos hp.pos e
   have hpe_split:((p^e:ℕ):ℝ) =((p^e:ℕ):ℝ)^((1:ℝ)/4)*((p^e:ℕ):ℝ)^((3:ℝ)/4):=by
     rw [← rpow_add hpe_pos];norm_num
   have hmul_pow:((p^e:ℕ):ℝ)*((p^(k-e):ℕ):ℝ)=((p^k:ℕ):ℝ):=by
     exact_mod_cast (show p^e*p^(k-e)=p^k by rw [← pow_add,Nat.add_sub_of_le he_le])
   calc ((p^e:ℕ):ℝ)*‖kloosterman (p^(k-e)) u' v'‖
       ≤ ((p^e:ℕ):ℝ)*(4*((p^(k-e):ℕ):ℝ)^((3:ℝ)/4)) :=mul_le_mul_of_nonneg_left hred_bound hpe_pos.le
     _=4*((p^e:ℕ):ℝ)^((1:ℝ)/4) *(((p^e:ℕ):ℝ)^((3:ℝ)/4)*((p^(k-e):ℕ):ℝ)^((3:ℝ)/4)):=by
         conv_lhs=>rw [hpe_split]
         ring
     _=4*(g:ℝ)^((1:ℝ)/4)*((p^k:ℕ):ℝ)^((3:ℝ)/4):=by rw [hg_eq,← mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),hmul_pow]
lemma nat_gcd_mul_mul_of_coprime {x1 x2 y1 y2 a b:ℕ} (hab:Nat.Coprime a b) (hx1:x1∣a) (hy1:y1∣a) (hx2:x2∣b) (hy2:y2∣b) : Nat.gcd (x1*x2) (y1*y2)=Nat.gcd x1 y1*Nat.gcd x2 y2:=by
 have h12:Nat.Coprime x1 y2:=(hab.coprime_dvd_left hx1).coprime_dvd_right hy2
 have h21:Nat.Coprime x2 y1:=(hab.symm.coprime_dvd_left hx2).coprime_dvd_right hy1
 have hxx:Nat.Coprime x1 x2:=(hab.coprime_dvd_left hx1).coprime_dvd_right hx2
 have hyy:Nat.Coprime y1 y2:=(hab.coprime_dvd_left hy1).coprime_dvd_right hy2
 rw [Nat.gcd_comm (x1*x2),hxx.gcd_mul,Nat.gcd_comm _ x1,Nat.gcd_comm _ x2,hyy.gcd_mul,hyy.gcd_mul,h12.gcd_eq_one,mul_one,h21.gcd_eq_one,one_mul]
lemma kloosterman_bound_omega (q:ℕ) [hq:NeZero q] (u v:ℤ) : ‖kloosterman q u v‖ ≤ (4:ℝ)^q.primeFactors.card *(Nat.gcd (Int.gcd u (q:ℤ)) (Int.gcd v (q:ℤ)):ℝ)^((1:ℝ)/4) *(q:ℝ)^((3:ℝ)/4):=by
 revert hq
 induction q using Nat.recOnPosPrimePosCoprime generalizing u v with
 | zero =>
   intro h0;exact absurd rfl h0.out
 | one =>
   intro _;simpa using kloosterman_one u v
 | prime_pow p k hp hk =>
   intro _
   have:Fact p.Prime:=⟨hp⟩
   have hcard:(p^k).primeFactors.card=1:=by
     rw [Nat.primeFactors_pow p (Nat.ne_of_gt hk),hp.primeFactors];simp
   rw [hcard,pow_one];exact kloosterman_prime_pow_bound hk u v
 | coprime a b ha1 hb1 hab iha ihb =>
   intro _
   have ha:0<a:=lt_trans zero_lt_one ha1
   have hb:0<b:=lt_trans zero_lt_one hb1
   have:NeZero a:=⟨Nat.ne_of_gt ha⟩
   have:NeZero b:=⟨Nat.ne_of_gt hb⟩
   rw [kloosterman_mul_coprime hab u v,norm_mul]
   have h1:=iha (Nat.gcdB a b*u) (Nat.gcdB a b*v)
   have h2:=ihb (Nat.gcdA a b*u) (Nat.gcdA a b*v)
   rw [int_gcd_mul_coprime_left (isCoprime_gcdB_left hab),int_gcd_mul_coprime_left (isCoprime_gcdB_left hab)] at h1;rw [int_gcd_mul_coprime_left (isCoprime_gcdA_right hab),int_gcd_mul_coprime_left (isCoprime_gcdA_right hab)] at h2
   have hcard_mul:(a*b).primeFactors.card=a.primeFactors.card+b.primeFactors.card:=by rw [Nat.primeFactors_mul (Nat.ne_of_gt ha) (Nat.ne_of_gt hb),card_union_of_disjoint hab.disjoint_primeFactors]
   have hgcd_mul : Nat.gcd (Int.gcd u ((a*b:ℕ):ℤ)) (Int.gcd v ((a*b:ℕ):ℤ)) =Nat.gcd (Int.gcd u (a:ℤ)) (Int.gcd v (a:ℤ)) *Nat.gcd (Int.gcd u (b:ℤ)) (Int.gcd v (b:ℤ)):=by
     rw [int_gcd_mul_right_coprime u hab,int_gcd_mul_right_coprime v hab]
     exact nat_gcd_mul_mul_of_coprime hab
       (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right u (a:ℤ)))
       (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right v (a:ℤ)))
       (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right u (b:ℤ)))
       (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right v (b:ℤ)))
   calc ‖kloosterman a (Nat.gcdB a b*u) (Nat.gcdB a b*v)‖ *
           ‖kloosterman b (Nat.gcdA a b*u) (Nat.gcdA a b*v)‖
       ≤ ((4:ℝ)^a.primeFactors.card *(Nat.gcd (Int.gcd u (a:ℤ)) (Int.gcd v (a:ℤ)):ℝ)^((1:ℝ)/4) *(a:ℝ)^((3:ℝ)/4)) *((4:ℝ)^b.primeFactors.card *(Nat.gcd (Int.gcd u (b:ℤ)) (Int.gcd v (b:ℤ)):ℝ)^((1:ℝ)/4) *(b:ℝ)^((3:ℝ)/4)) :=mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
     _=((4:ℝ)^a.primeFactors.card*(4:ℝ)^b.primeFactors.card) *((Nat.gcd (Int.gcd u (a:ℤ)) (Int.gcd v (a:ℤ)):ℝ)^((1:ℝ)/4) *(Nat.gcd (Int.gcd u (b:ℤ)) (Int.gcd v (b:ℤ)):ℝ)^((1:ℝ)/4)) *((a:ℝ)^((3:ℝ)/4)*(b:ℝ)^((3:ℝ)/4)):=by ring
     _=(4:ℝ)^(a*b).primeFactors.card *(Nat.gcd (Int.gcd u ((a*b:ℕ):ℤ)) (Int.gcd v ((a*b:ℕ):ℤ)):ℝ)^((1:ℝ)/4) *((a*b:ℕ):ℝ)^((3:ℝ)/4):=by rw [← pow_add,← hcard_mul,← mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),← Nat.cast_mul,← hgcd_mul,← mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),← Nat.cast_mul]
theorem kloosterman_bound : ∃ C:ℝ,0<C∧∀ (q:ℕ) [NeZero q],∀ (u v:ℤ),‖kloosterman q u v‖ ≤ C*((Nat.gcd (Int.gcd u q) (Int.gcd v q):ℝ)^((1:ℝ)/4))*(q:ℝ)^((7:ℝ)/8):=by
 set N:ℕ:=4^8
 have h4pos:(0:ℝ)<(4:ℝ)^N:=pow_pos (by norm_num:(0:ℝ)<4) N
 refine ⟨(4:ℝ)^N,h4pos,?_⟩
 intro q _ u v
 have hq:0<q:=Nat.pos_of_ne_zero (NeZero.ne q)
 have homega:(4:ℝ)^q.primeFactors.card≤(4:ℝ)^N*(q:ℝ)^((1:ℝ)/8):=by
   have hsplit:(4:ℝ)^q.primeFactors.card =(∏ _p∈q.primeFactors.filter (·<N),(4:ℝ)) *(∏ _p∈q.primeFactors.filter (fun p=>¬ p<N),(4:ℝ)):=by rw [prod_filter_mul_prod_filter_not,prod_const]
   have hleft:∏ _p∈q.primeFactors.filter (·<N),(4:ℝ)≤(4:ℝ)^N:=by
     rw [prod_const]
     have hsub:q.primeFactors.filter (·<N)⊆range N:=fun p hp =>
       mem_range.mpr (mem_filter.mp hp).2
     have hcard:(q.primeFactors.filter (·<N)).card≤N:=by simpa using card_le_card hsub
     exact pow_le_pow_right₀ (by norm_num) hcard
   have hright:∏ _p∈q.primeFactors.filter (fun p=>¬ p<N),(4:ℝ) ≤ (q:ℝ)^((1:ℝ)/8):=by
     have hle_p:∀ p∈q.primeFactors.filter (fun p=>¬ p<N),(4:ℝ)≤(p:ℝ)^((1:ℝ)/8):=by
       intro p hp
       have hNp:(N:ℝ)≤(p:ℝ):=by
         exact_mod_cast Nat.le_of_not_lt (mem_filter.mp hp).2
       have h4:(4:ℝ)=(N:ℝ)^((1:ℝ)/8):=by
         have hNval:(N:ℝ)=(4:ℝ)^(8:ℕ):=by norm_cast
         rw [hNval,← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤4)]
         norm_num
       rw [h4]
       exact rpow_le_rpow (Nat.cast_nonneg N) hNp (by norm_num)
     have hprod_le:(∏ p∈q.primeFactors,(p:ℝ))≤(q:ℝ):=by
       have hnat:∏ p∈q.primeFactors,p≤q :=Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
       rw [← Nat.cast_prod]
       exact_mod_cast hnat
     have hone_le_other : (1:ℝ)≤∏ p∈q.primeFactors.filter (·<N),(p:ℝ)^((1:ℝ)/8):=by
       apply Finset.one_le_prod
       intro p hp
       have hp1:(1:ℝ)≤(p:ℝ):=by
         exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le
       exact one_le_rpow hp1 (by norm_num)
     calc ∏ _p∈q.primeFactors.filter (fun p=>¬ p<N),(4:ℝ)
         ≤ ∏ p∈q.primeFactors.filter (fun p=>¬ p<N),(p:ℝ)^((1:ℝ)/8) :=prod_le_prod (fun _ _=>by norm_num) hle_p
       _≤(∏ p∈q.primeFactors.filter (·<N),(p:ℝ)^((1:ℝ)/8)) *(∏ p∈q.primeFactors.filter (fun p=>¬ p<N),(p:ℝ)^((1:ℝ)/8)) :=le_mul_of_one_le_left
             (prod_nonneg fun p _=>rpow_nonneg (Nat.cast_nonneg p) _) hone_le_other
       _=∏ p∈q.primeFactors,(p:ℝ)^((1:ℝ)/8) :=prod_filter_mul_prod_filter_not _ _ _
       _=(∏ p∈q.primeFactors,(p:ℝ))^((1:ℝ)/8):=by
           rw [Real.finsetProd_rpow]
           intro p _;exact Nat.cast_nonneg p
       _≤(q:ℝ)^((1:ℝ)/8) :=rpow_le_rpow (prod_nonneg fun p _=>Nat.cast_nonneg p) hprod_le (by norm_num)
   rw [hsplit]
   exact mul_le_mul hleft hright
     (prod_nonneg fun _ _=>by norm_num) h4pos.le
 have hmain:=kloosterman_bound_omega q u v
 have hq_rpow:(q:ℝ)^((1:ℝ)/8)*(q:ℝ)^((3:ℝ)/4)=(q:ℝ)^((7:ℝ)/8):=by
   rw [← rpow_add (by exact_mod_cast hq)]
   norm_num
 calc ‖kloosterman q u v‖
     ≤ (4:ℝ)^q.primeFactors.card *(Nat.gcd (Int.gcd u (q:ℤ)) (Int.gcd v (q:ℤ)):ℝ)^((1:ℝ)/4) *(q:ℝ)^((3:ℝ)/4):=hmain
   _≤((4:ℝ)^N*(q:ℝ)^((1:ℝ)/8)) *(Nat.gcd (Int.gcd u (q:ℤ)) (Int.gcd v (q:ℤ)):ℝ)^((1:ℝ)/4) *(q:ℝ)^((3:ℝ)/4):=by
       gcongr
   _=(4:ℝ)^N *(Nat.gcd (Int.gcd u (q:ℤ)) (Int.gcd v (q:ℤ)):ℝ)^((1:ℝ)/4) *((q:ℝ)^((1:ℝ)/8)*(q:ℝ)^((3:ℝ)/4)):=by
       generalize (4:ℝ)^N=C0
       ring
   _=(4:ℝ)^N *(Nat.gcd (Int.gcd u (q:ℤ)) (Int.gcd v (q:ℤ)):ℝ)^((1:ℝ)/4) *(q:ℝ)^((7:ℝ)/8):=by rw [hq_rpow]
end KloostermanHelper
open scoped BigOperators
open Finset
namespace SL2CountHelper
open KloostermanHelper (eUnit kloosterman ramanujan eUnit_zero eUnit_add eUnit_neg star_eUnit norm_eUnit)
noncomputable def SmallCSet (R C_small:ℕ):Finset (ℤ × ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(C_small:ℤ)) C_small) ×ˢ (Icc (-(R:ℤ)) R)))).filter
   (fun g=>g.1*g.2.2.2-g.2.1*g.2.2.1=1)
lemma harmonic_le_log_add_one (R:ℕ) (hR:1≤R) : ∑ k∈Icc 1 R,(1:ℝ)/(k:ℝ)≤log (R:ℝ)+1:=by
 induction R with
 | zero=>omega
 | succ n ih =>
   by_cases hn:n=0
   · subst hn;simp
   · have hn1:1≤n:=Nat.pos_of_ne_zero hn
     rw [sum_Icc_succ_top (by omega:1≤n+1)]
     have hih:=ih hn1
     have hlog:(1:ℝ)/((n+1:ℕ):ℝ)≤log ((n+1:ℕ):ℝ)-log (n:ℝ):=by
       have hn_pos:(0:ℝ)<(n:ℝ):=by positivity
       have hn1_pos:(0:ℝ)<((n+1:ℕ):ℝ):=by positivity
       rw [← log_div hn1_pos.ne' hn_pos.ne']
       have h1:(1:ℝ)-(n:ℝ)/((n+1:ℕ):ℝ)≤log (((n+1:ℕ):ℝ)/(n:ℝ)):=by
         have:=one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
         rwa [inv_div] at this
       have h2:(1:ℝ)-(n:ℝ)/((n+1:ℕ):ℝ)=1/((n+1:ℕ):ℝ):=by push_cast;field_simp;ring
       linarith
     linarith
lemma card_filter_mod_le (R m:ℕ) (hm:1≤ m) (r:ℤ) : ((Icc (-(R:ℤ)) R).filter (fun b=>(m:ℤ)∣(b-r))).card≤2*R/m+1:=by
 set S:=(Icc (-(R:ℤ)) R).filter (fun b=>(m:ℤ)∣(b-r))
 by_cases hne:S.Nonempty
 · let b0:=S.min' hne
   have hb0:b0∈S:=min'_mem S hne
   have hb0_mem:-(R:ℤ)≤b0∧b0≤R:=mem_Icc.mp (mem_filter.mp hb0).1
   have hb0_dvd:(m:ℤ)∣(b0-r):=(mem_filter.mp hb0).2
   have hcard:S.card≤(range (2*R/m+1)).card:=by
     refine card_le_card_of_injOn (fun b=>((b-b0)/(m:ℤ)).toNat) ?_ ?_
     · intro b hb
       rw [Finset.mem_coe] at hb ⊢
       have hb_ge:b0≤b:=min'_le S b hb
       have hb_mem:-(R:ℤ)≤b∧b≤R:=mem_Icc.mp (mem_filter.mp hb).1
       have hb_dvd:(m:ℤ)∣(b-r):=(mem_filter.mp hb).2
       have hdiff_dvd:(m:ℤ)∣(b-b0):=by
         have:b-b0=(b-r)-(b0-r):=by ring
         rw [this];exact dvd_sub hb_dvd hb0_dvd
       have hnn:0≤(b-b0)/(m:ℤ):=Int.ediv_nonneg (by omega) (by omega)
       have hmul:(m:ℤ)*((b-b0)/(m:ℤ))=b-b0:=Int.mul_ediv_cancel' hdiff_dvd
       have hle:(b-b0)/(m:ℤ)≤((2*R/m:ℕ):ℤ):=by
         have h1:b-b0≤(2*R:ℕ):=by push_cast;omega
         have h2:(m:ℤ)*((b-b0)/(m:ℤ))≤(2*R:ℕ):=by omega
         have h3:((b-b0)/(m:ℤ))≤(2*R:ℕ)/(m:ℤ):=by exact (Int.le_ediv_iff_mul_le (by omega)).mpr (by rw [mul_comm];exact h2)
         exact h3.trans_eq (by rw [Int.natCast_ediv])
       dsimp only;rw [mem_range];omega
     · intro b1 hb1 b2 hb2 heq
       rw [Finset.mem_coe] at hb1 hb2;dsimp only at heq
       have h1_ge:b0≤b1:=min'_le S b1 hb1
       have h2_ge:b0≤b2:=min'_le S b2 hb2
       have hd1:(m:ℤ)∣(b1-b0):=by
         have:b1-b0=(b1-r)-(b0-r):=by ring
         rw [this];exact dvd_sub (mem_filter.mp hb1).2 hb0_dvd
       have hd2:(m:ℤ)∣(b2-b0):=by
         have:b2-b0=(b2-r)-(b0-r):=by ring
         rw [this];exact dvd_sub (mem_filter.mp hb2).2 hb0_dvd
       have hnn1:0≤(b1-b0)/(m:ℤ):=Int.ediv_nonneg (by omega) (by omega)
       have hnn2:0≤(b2-b0)/(m:ℤ):=Int.ediv_nonneg (by omega) (by omega)
       have hdiv:(b1-b0)/(m:ℤ)=(b2-b0)/(m:ℤ):=by omega
       have hm1:=Int.mul_ediv_cancel' hd1
       have hm2:=Int.mul_ediv_cancel' hd2
       rw [hdiv] at hm1;omega
   simpa using hcard
 · simp [not_nonempty_iff_eq_empty.mp hne]
lemma card_filter_mul_cong_le (R:ℕ) (a c:ℤ) (ha:a≠0) : ((Icc (-(R:ℤ)) R).filter (fun b=>a∣(1+b*c))).card≤2*R/a.natAbs+1:=by
 set S:=(Icc (-(R:ℤ)) R).filter (fun b=>a∣(1+b*c))
 by_cases hne:S.Nonempty
 · obtain ⟨b0,hb0⟩:=hne
   have hb0_dvd:a∣(1+b0*c):=(mem_filter.mp hb0).2
   have hcop:IsCoprime a c:=by
     obtain ⟨k,hk⟩:=hb0_dvd
     refine ⟨k,-b0,?_⟩
     linarith
   have hsub:S⊆(Icc (-(R:ℤ)) R).filter (fun b=>(a.natAbs:ℤ)∣(b-b0)):=by
     intro b hb;rw [mem_filter] at hb ⊢
     refine ⟨hb.1,?_⟩
     have hd:a∣((1+b*c)-(1+b0*c)):=dvd_sub hb.2 hb0_dvd
     have hmul:a∣(b-b0)*c:=by
       convert hd using 1;ring
     have hd':a∣(b-b0):=hcop.dvd_of_dvd_mul_right hmul
     exact Int.natAbs_dvd.mpr hd'
   exact (card_le_card hsub).trans (card_filter_mod_le R a.natAbs (Int.natAbs_pos.mpr ha) b0)
 · simp [not_nonempty_iff_eq_empty.mp hne]
theorem small_c_bound (R C_small:ℕ) (hR:1≤R) : ((SmallCSet R C_small).card:ℝ) ≤ 12*(R:ℝ)+8*(C_small:ℝ)*(R:ℝ)*(log (R:ℝ)+2):=by
 classical
 let S:=SmallCSet R C_small
 let S_c0:=S.filter (fun g=>g.2.2.1=0)
 let S_a0:=S.filter (fun g=>g.2.2.1≠0∧g.1=0)
 let S_nz:=S.filter (fun g=>g.2.2.1≠0∧g.1≠0)
 have hcov:S⊆S_c0∪(S_a0∪S_nz):=by
   intro g hg
   by_cases hc:g.2.2.1=0
   · exact mem_union_left _ (mem_filter.mpr ⟨hg,hc⟩)
   · by_cases ha:g.1=0
     · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hg,hc,ha⟩))
     · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hg,hc,ha⟩))
 have hcard_split:S.card≤S_c0.card+S_a0.card+S_nz.card:=by
   calc S.card≤(S_c0∪(S_a0∪S_nz)).card:=card_le_card hcov
     _≤S_c0.card+(S_a0∪S_nz).card:=card_union_le _ _
     _≤S_c0.card+(S_a0.card+S_nz.card):=Nat.add_le_add_left (card_union_le _ _) _
     _=S_c0.card+S_a0.card+S_nz.card:=by omega
 have h_c0:S_c0.card≤6*R:=by
   have hinj:S_c0.card≤(({(1:ℤ),-1}:Finset ℤ) ×ˢ Icc (-(R:ℤ)) R).card:=by
     refine card_le_card_of_injOn (fun g=>(g.1,g.2.1)) ?_ ?_
     · intro g hg
       rw [Finset.mem_coe] at hg ⊢;simp only [S_c0,S,SmallCSet,mem_filter,mem_product] at hg
       have hdet:g.1*g.2.2.2=1:=by
         have:=hg.1.2;rw [hg.2] at this;linarith
       have ha1:g.1=1∨g.1=-1:=Int.eq_one_or_neg_one_of_mul_eq_one hdet
       exact mem_product.mpr ⟨by simp [ha1],hg.1.1.2.1⟩
     · intro g1 hg1 g2 hg2 heq
       rw [Finset.mem_coe] at hg1 hg2;dsimp only at heq;simp only [S_c0,S,SmallCSet,mem_filter,mem_product] at hg1 hg2
       have ⟨h1,h2⟩:=Prod.mk.inj heq
       have h3:g1.2.2.1=g2.2.2.1:=by rw [hg1.2,hg2.2]
       have hd1:g1.1*g1.2.2.2=1:=by have:=hg1.1.2;rw [hg1.2] at this;linarith
       have hd2:g2.1*g2.2.2.2=1:=by have:=hg2.1.2;rw [hg2.2] at this;linarith
       have ha_ne:g1.1≠0:=by intro hz;rw [hz,zero_mul] at hd1;omega
       have h4:g1.2.2.2=g2.2.2.2:=mul_left_cancel₀ ha_ne (by rw [hd1,h1,hd2])
       exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
   have hcard_prod:(({(1:ℤ),-1}:Finset ℤ) ×ˢ Icc (-(R:ℤ)) R).card≤2*(2*R+1):=by
     rw [card_product,Int.card_Icc]
     have h2:({(1:ℤ),-1}:Finset ℤ).card≤2:=by decide
     have hr:((R:ℤ)+1 - -(R:ℤ)).toNat=2*R+1:=by omega
     rw [hr];exact Nat.mul_le_mul_right _ h2
   omega
 have h_a0:S_a0.card≤6*R:=by
   have hinj:S_a0.card≤(({(1:ℤ),-1}:Finset ℤ) ×ˢ Icc (-(R:ℤ)) R).card:=by
     refine card_le_card_of_injOn (fun g=>(g.2.1,g.2.2.2)) ?_ ?_
     · intro g hg
       rw [Finset.mem_coe] at hg ⊢;simp only [S_a0,S,SmallCSet,mem_filter,mem_product] at hg
       have hdet:(-g.2.1)*g.2.2.1=1:=by
         have:=hg.1.2;rw [hg.2.2] at this;linarith
       have hb1:g.2.1=1∨g.2.1=-1:=by
         rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h <;> omega
       exact mem_product.mpr ⟨by simp [hb1],hg.1.1.2.2.2⟩
     · intro g1 hg1 g2 hg2 heq
       rw [Finset.mem_coe] at hg1 hg2;dsimp only at heq;simp only [S_a0,S,SmallCSet,mem_filter,mem_product] at hg1 hg2
       have h1:g1.1=g2.1:=by rw [hg1.2.2,hg2.2.2]
       have ⟨h2,h4⟩:=Prod.mk.inj heq
       have hc1:g1.2.1*g1.2.2.1=-1:=by have:=hg1.1.2;rw [hg1.2.2] at this;linarith
       have hc2:g2.2.1*g2.2.2.1=-1:=by have:=hg2.1.2;rw [hg2.2.2] at this;linarith
       have hb_ne:g1.2.1≠0:=by intro hz;rw [hz,zero_mul] at hc1;omega
       have h3:g1.2.2.1=g2.2.2.1:=mul_left_cancel₀ hb_ne (by rw [hc1,h2,hc2])
       exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
   have hcard_prod:(({(1:ℤ),-1}:Finset ℤ) ×ˢ Icc (-(R:ℤ)) R).card≤2*(2*R+1):=by
     rw [card_product,Int.card_Icc]
     have h2:({(1:ℤ),-1}:Finset ℤ).card≤2:=by decide
     have hr:((R:ℤ)+1 - -(R:ℤ)).toNat=2*R+1:=by omega
     rw [hr];exact Nat.mul_le_mul_right _ h2
   omega
 let A_nz:=(Icc (-(R:ℤ)) R).filter (fun a=>a≠0)
 let C_nz:=(Icc (-(C_small:ℤ)) C_small).filter (fun c=>c≠0)
 have h_nz_card:S_nz.card ≤ ∑ ac∈A_nz ×ˢ C_nz,((Icc (-(R:ℤ)) R).filter (fun b=>ac.1∣(1+b*ac.2))).card:=by
   let T:=(A_nz ×ˢ C_nz).sigma (fun ac=>(Icc (-(R:ℤ)) R).filter (fun b=>ac.1∣(1+b*ac.2)))
   rw [← card_sigma]
   refine card_le_card_of_injOn (fun g=>⟨(g.1,g.2.2.1),g.2.1⟩) ?_ ?_
   · intro g hg
     rw [Finset.mem_coe] at hg ⊢;simp only [S_nz,S,SmallCSet,mem_filter,mem_product] at hg;simp only [mem_sigma,mem_product,A_nz,C_nz,mem_filter]
     refine ⟨⟨⟨hg.1.1.1,hg.2.2⟩,⟨hg.1.1.2.2.1,hg.2.1⟩⟩,hg.1.1.2.1,?_⟩
     exact ⟨g.2.2.2,by linarith [hg.1.2]⟩
   · intro g1 hg1 g2 hg2 heq
     rw [Finset.mem_coe] at hg1 hg2;dsimp only at heq;simp only [S_nz,S,SmallCSet,mem_filter,mem_product] at hg1 hg2
     have hf:(g1.1,g1.2.2.1)=(g2.1,g2.2.2.1):=congrArg Sigma.fst heq
     have ⟨h1,h3⟩:=Prod.mk.inj hf
     have h2:g1.2.1=g2.2.1:=by
       have hs:=(Sigma.ext_iff.mp heq).2
       simpa [h1,h3] using hs
     have h4:g1.2.2.2=g2.2.2.2:=by
       apply mul_left_cancel₀ hg1.2.2
       have e1:=hg1.1.2
       have e2:=hg2.1.2
       rw [h1,h2,h3] at e1;rw [h1];linarith
     exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
 have h_nz_bound:(S_nz.card:ℝ)≤8*(C_small:ℝ)*(R:ℝ)*(log (R:ℝ)+2):=by
   have h1:(S_nz.card:ℝ) ≤ ∑ ac∈A_nz ×ˢ C_nz,((2*R/ac.1.natAbs+1:ℕ):ℝ):=by
     exact_mod_cast h_nz_card.trans (sum_le_sum fun ac hac =>card_filter_mul_cong_le R ac.1 ac.2 (mem_filter.mp (mem_product.mp hac).1).2)
   have h2:∑ ac∈A_nz ×ˢ C_nz,((2*R/ac.1.natAbs+1:ℕ):ℝ) =(C_nz.card:ℝ)*∑ a∈A_nz,((2*R/a.natAbs+1:ℕ):ℝ):=by
     rw [sum_product];simp only [sum_const,nsmul_eq_mul];rw [← mul_sum]
   have hC_card:C_nz.card≤2*C_small:=by
     have hsub:C_nz⊆(Icc 1 (C_small:ℤ))∪((Icc 1 (C_small:ℤ)).image Neg.neg):=by
       intro c hc;simp only [C_nz,mem_filter,mem_Icc] at hc
       by_cases hpos:0< c
       · exact mem_union_left _ (mem_Icc.mpr ⟨by omega,hc.1.2⟩)
       · exact mem_union_right _ (Finset.mem_image.mpr ⟨-c,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩)
     calc C_nz.card≤((Icc 1 (C_small:ℤ))∪((Icc 1 (C_small:ℤ)).image Neg.neg)).card :=
           card_le_card hsub
       _≤(Icc 1 (C_small:ℤ)).card+((Icc 1 (C_small:ℤ)).image Neg.neg).card :=card_union_le _ _
       _≤(Icc 1 (C_small:ℤ)).card+(Icc 1 (C_small:ℤ)).card :=Nat.add_le_add_left card_image_le _
       _=2*C_small:=by rw [Int.card_Icc];omega
   have hA_sum:∑ a∈A_nz,((2*R/a.natAbs+1:ℕ):ℝ) ≤ 2*∑ k∈Icc 1 R,(2*(R:ℝ)/(k:ℝ)+1):=by
     let posA:=(Icc 1 R).image (fun k:ℕ=>(k:ℤ))
     let negA:=(Icc 1 R).image (fun k:ℕ=>-(k:ℤ))
     have hsub:A_nz⊆posA∪negA:=by
       intro a ha;simp only [A_nz,mem_filter,mem_Icc] at ha
       by_cases hpos:0<a
       · exact mem_union_left _ (Finset.mem_image.mpr ⟨a.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩)
       · exact mem_union_right _ (Finset.mem_image.mpr ⟨(-a).toNat,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩)
     have hdisj:Disjoint posA negA:=by
       rw [disjoint_left]
       intro x hx hy;simp only [posA,negA,Finset.mem_image,mem_Icc] at hx hy
       obtain ⟨a,ha,rfl⟩:=hx
       obtain ⟨b,hb,hab⟩:=hy
       omega
     have hle1:∑ a∈A_nz,((2*R/a.natAbs+1:ℕ):ℝ) ≤ ∑ a∈posA,((2*R/a.natAbs+1:ℕ):ℝ)+∑ a∈negA,((2*R/a.natAbs+1:ℕ):ℝ):=by
       calc ∑ a∈A_nz,((2*R/a.natAbs+1:ℕ):ℝ)
           ≤ ∑ a∈posA∪negA,((2*R/a.natAbs+1:ℕ):ℝ) :=sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
         _=_:=sum_union hdisj
     have hpos_eq:∑ a∈posA,((2*R/a.natAbs+1:ℕ):ℝ) =∑ k∈Icc 1 R,((2*R/k+1:ℕ):ℝ):=by
       rw [sum_image (by intro x _ y _ h;dsimp only at h;omega)]
       refine sum_congr rfl fun k _=>by simp
     have hneg_eq:∑ a∈negA,((2*R/a.natAbs+1:ℕ):ℝ) =∑ k∈Icc 1 R,((2*R/k+1:ℕ):ℝ):=by
       rw [sum_image (by intro x _ y _ h;dsimp only at h;omega)]
       refine sum_congr rfl fun k _=>by simp
     rw [hpos_eq,hneg_eq,← two_mul] at hle1
     refine hle1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k hk=>?_) (by norm_num))
     push_cast
     have hdiv:((2*R/k:ℕ):ℝ)≤(2*(R:ℝ))/(k:ℝ):=by
       exact_mod_cast Nat.cast_div_le (m:=2*R) (n:=k) (α:=ℝ)
     linarith
   have hsum_eval:∑ k∈Icc 1 R,(2*(R:ℝ)/(k:ℝ)+1) ≤ 2*(R:ℝ)*(log (R:ℝ)+2):=by
     rw [sum_add_distrib,sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one]
     have h1:∑ k∈Icc 1 R,2*(R:ℝ)/(k:ℝ) =2*(R:ℝ)*∑ k∈Icc 1 R,(1:ℝ)/(k:ℝ):=by rw [mul_sum];refine sum_congr rfl fun k _=>by ring
     rw [h1]
     have hharm:=harmonic_le_log_add_one R hR
     have hR_pos:(0:ℝ)≤(R:ℝ):=by positivity
     have hsub:((R+1-1:ℕ):ℝ)=(R:ℝ):=by simp
     rw [hsub];nlinarith
   calc (S_nz.card:ℝ)
       ≤ (C_nz.card:ℝ)*∑ a∈A_nz,((2*R/a.natAbs+1:ℕ):ℝ):=by linarith
     _≤(2*(C_small:ℝ))*(2*(2*(R:ℝ)*(log (R:ℝ)+2))):=by
         apply mul_le_mul
         · exact_mod_cast hC_card
         · exact hA_sum.trans (mul_le_mul_of_nonneg_left hsum_eval (by norm_num))
         · exact sum_nonneg fun _ _=>by positivity
         · positivity
     _=8*(C_small:ℝ)*(R:ℝ)*(log (R:ℝ)+2):=by ring
 have hcast:(S.card:ℝ)≤(S_c0.card:ℝ)+(S_a0.card:ℝ)+(S_nz.card:ℝ):=by
   exact_mod_cast hcard_split
 have hc0':(S_c0.card:ℝ)≤6*(R:ℝ):=by exact_mod_cast h_c0
 have ha0':(S_a0.card:ℝ)≤6*(R:ℝ):=by exact_mod_cast h_a0
 linarith
lemma harmonic_ap_bound (A B M:ℕ) (hA:1≤A) (hAB:A≤B) (hM:1≤M) (c0:ZMod M) :
   |∑ c∈(Ioc A B).filter (fun c:ℕ=>(c:ZMod M)=c0),(1:ℝ)/(c:ℝ) - log ((B:ℝ)/(A:ℝ))/(M:ℝ)|≤1/(A:ℝ):=by
 classical
 have:NeZero M:=⟨by omega⟩
 set S:=(Ioc A B).filter (fun c:ℕ=>(c:ZMod M)=c0)
 have hA_pos:(0:ℝ)<(A:ℝ):=by positivity
 have hB_pos:(0:ℝ)<(B:ℝ):=by
   have:1≤B:=hA.trans hAB
   positivity
 have hM_pos:(0:ℝ)<(M:ℝ):=by positivity
 let r0:ℕ:=(c0-((A+1:ℕ):ZMod M)).val
 let cFirst:ℕ:=A+1+r0
 have hr0_lt:r0<M:=ZMod.val_lt _
 have hcFirst_mod:(cFirst:ZMod M)=c0:=by
   simp only [cFirst,Nat.cast_add,r0,ZMod.natCast_zmod_val];ring
 have hcFirst_gt:A< cFirst:=by omega
 have hcFirst_le:cFirst≤A+M:=by omega
 by_cases hB_lt:B< cFirst
 ·
   have hS_empty:S=∅:=by
     rw [eq_empty_iff_forall_notMem]
     intro c hc;simp only [S,mem_filter,mem_Ioc] at hc
     have hdiff:((c-(A+1):ℕ):ZMod M)=c0-((A+1:ℕ):ZMod M):=by
       have hle:A+1≤ c:=by omega
       rw [Nat.cast_sub hle,hc.2]
     have hmod_eq:(c-(A+1)) % M=r0:=by
       have:=congrArg ZMod.val hdiff
       rw [ZMod.val_natCast] at this;exact this
     have hle_c:r0≤ c-(A+1):=by rw [← hmod_eq];exact Nat.mod_le _ _
     omega
   rw [hS_empty,sum_empty,zero_sub,abs_neg]
   have hlog_nn:0≤log ((B:ℝ)/(A:ℝ))/(M:ℝ):=by
     apply div_nonneg (log_nonneg _) hM_pos.le
     rw [one_le_div hA_pos];exact_mod_cast hAB
   rw [abs_of_nonneg hlog_nn,div_le_iff₀ hM_pos]
   calc log ((B:ℝ)/(A:ℝ))
       ≤ (B:ℝ)/(A:ℝ)-1:=log_le_sub_one_of_pos (div_pos hB_pos hA_pos)
     _=((B:ℝ)-(A:ℝ))/(A:ℝ):=by field_simp
     _≤(M:ℝ)/(A:ℝ):=by
         apply div_le_div_of_nonneg_right _ hA_pos.le
         have hsub_le:B-A≤M:=by omega
         have:(B:ℝ)-(A:ℝ)=((B-A:ℕ):ℝ):=by rw [Nat.cast_sub hAB]
         rw [this];exact_mod_cast hsub_le
     _=1/(A:ℝ)*(M:ℝ):=by ring
 ·
   have hcFirst_le_B:cFirst≤B:=by omega
   let k:ℕ:=(B-cFirst)/M+1
   have hk_pos:1≤k:=Nat.succ_le_succ (Nat.zero_le _)
   have hS_eq:S=(range k).image (fun j=>cFirst+j*M):=by
     ext c
     simp only [S,mem_filter,mem_Ioc,Finset.mem_image,mem_range]
     constructor
     · rintro ⟨⟨hAc,hcB⟩,hcmod⟩
       have hdiff:((c-(A+1):ℕ):ZMod M)=c0-((A+1:ℕ):ZMod M):=by rw [Nat.cast_sub (by omega),hcmod]
       have hmod_eq:(c-(A+1)) % M=r0:=by
         have:=congrArg ZMod.val hdiff
         rwa [ZMod.val_natCast] at this
       have hcf_le:cFirst≤ c:=by
         have:=Nat.mod_le (c-(A+1)) M
         omega
       have hdvd:M∣(c-cFirst):=by rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hcf_le,hcmod,hcFirst_mod,sub_self]
       obtain ⟨j,hj⟩:=hdvd
       have hj_eq:j*M=c-cFirst:=by linarith [mul_comm j M]
       refine ⟨j,?_,by omega⟩
       have hjm:j*M≤B-cFirst:=by omega
       have hjle:j≤(B-cFirst)/M:=(Nat.le_div_iff_mul_le (by omega)).mpr hjm
       omega
     · rintro ⟨j,hj,rfl⟩
       have hjle:j≤(B-cFirst)/M:=by omega
       have hjm:j*M≤B-cFirst:=(Nat.le_div_iff_mul_le (by omega)).mp hjle
       refine ⟨⟨by omega,by omega⟩,?_⟩
       simp [hcFirst_mod]
   have hsum_eq:∑ c∈S,(1:ℝ)/(c:ℝ) =∑ j∈range k,(1:ℝ)/((cFirst+j*M:ℕ):ℝ):=by
     rw [hS_eq,sum_image]
     intro j1 _ j2 _ heq;dsimp only at heq
     have:j1*M=j2*M:=by omega
     exact Nat.eq_of_mul_eq_mul_right (by omega) this
   rw [hsum_eq,abs_le]
   have hlast_le:cFirst+(k-1)*M≤B:=by
     have:(k-1)*M≤B-cFirst:=Nat.div_mul_le_self (B-cFirst) M
     omega
   have hnext_gt:B< cFirst+k*M:=by
     have h1:B-cFirst<((B-cFirst)/M+1)*M:=by
       have:=Nat.lt_div_mul_add (a:=B-cFirst) (b:=M) (by omega)
       linarith
     change B< cFirst+((B-cFirst)/M+1)*M
     omega
   constructor
   ·
     have hstep:∀ j∈range k,log ((cFirst+(j+1)*M:ℕ):ℝ)-log ((cFirst+j*M:ℕ):ℝ) ≤ (M:ℝ)/((cFirst+j*M:ℕ):ℝ):=by
       intro j _
       have h1:(0:ℝ)<((cFirst+j*M:ℕ):ℝ):=by positivity
       have h2:(0:ℝ)<((cFirst+(j+1)*M:ℕ):ℝ):=by positivity
       rw [← log_div h2.ne' h1.ne']
       calc log (((cFirst+(j+1)*M:ℕ):ℝ)/((cFirst+j*M:ℕ):ℝ))
           ≤ ((cFirst+(j+1)*M:ℕ):ℝ)/((cFirst+j*M:ℕ):ℝ)-1 :=log_le_sub_one_of_pos (div_pos h2 h1)
         _=(M:ℝ)/((cFirst+j*M:ℕ):ℝ):=by
             rw [div_sub_one h1.ne']
             congr 1;push_cast;ring
     have htel:∑ j∈range k,(log ((cFirst+(j+1)*M:ℕ):ℝ)-log ((cFirst+j*M:ℕ):ℝ)) =log ((cFirst+k*M:ℕ):ℝ)-log (cFirst:ℝ):=by
       have:=sum_range_sub (fun j=>log ((cFirst+j*M:ℕ):ℝ)) k
       simpa using this
     have hsum_ge:log ((cFirst+k*M:ℕ):ℝ)-log (cFirst:ℝ) ≤ (M:ℝ)*∑ j∈range k,(1:ℝ)/((cFirst+j*M:ℕ):ℝ):=by
       rw [← htel,mul_sum]
       refine sum_le_sum fun j hj=>?_
       have:=hstep j hj
       linarith [show (M:ℝ)*((1:ℝ)/((cFirst+j*M:ℕ):ℝ)) =(M:ℝ)/((cFirst+j*M:ℕ):ℝ) by ring]
     have hlogB:log (B:ℝ)≤log ((cFirst+k*M:ℕ):ℝ) :=log_le_log hB_pos (by exact_mod_cast hnext_gt.le)
     have hlogCf:log (cFirst:ℝ)-log (A:ℝ)≤(M:ℝ)/(A:ℝ):=by
       have hcf_pos:(0:ℝ)<(cFirst:ℝ):=by positivity
       rw [← log_div hcf_pos.ne' hA_pos.ne']
       calc log ((cFirst:ℝ)/(A:ℝ))
           ≤ (cFirst:ℝ)/(A:ℝ)-1:=log_le_sub_one_of_pos (div_pos hcf_pos hA_pos)
         _=((cFirst:ℝ)-(A:ℝ))/(A:ℝ):=by field_simp
         _≤(M:ℝ)/(A:ℝ):=by
             apply div_le_div_of_nonneg_right _ hA_pos.le
             have:(cFirst:ℝ)≤(A:ℝ)+(M:ℝ):=by exact_mod_cast hcFirst_le
             linarith
     have hlog_div:log ((B:ℝ)/(A:ℝ))=log (B:ℝ)-log (A:ℝ) :=log_div hB_pos.ne' hA_pos.ne'
     have hM_mul:log ((B:ℝ)/(A:ℝ))-(M:ℝ)/(A:ℝ) ≤ (M:ℝ)*∑ j∈range k,(1:ℝ)/((cFirst+j*M:ℕ):ℝ):=by linarith
     have hdiv_M:=div_le_div_of_nonneg_right hM_mul hM_pos.le
     have hlhs:(log ((B:ℝ)/(A:ℝ))-(M:ℝ)/(A:ℝ))/(M:ℝ) =log ((B:ℝ)/(A:ℝ))/(M:ℝ)-1/(A:ℝ):=by field_simp
     have hrhs:((M:ℝ)*∑ j∈range k,(1:ℝ)/((cFirst+j*M:ℕ):ℝ))/(M:ℝ) =∑ j∈range k,(1:ℝ)/((cFirst+j*M:ℕ):ℝ):=by field_simp
     linarith
   ·
     have hk_eq:k=(k-1)+1:=by omega
     have hsplit:∑ j∈range k,(1:ℝ)/((cFirst+j*M:ℕ):ℝ) =(1:ℝ)/(cFirst:ℝ) +∑ j∈range (k-1),(1:ℝ)/((cFirst+(j+1)*M:ℕ):ℝ):=by
       conv_lhs=>rw [hk_eq]
       rw [sum_range_succ'];simp [add_comm]
     have hstep:∀ j∈range (k-1),(M:ℝ)/((cFirst+(j+1)*M:ℕ):ℝ) ≤ log ((cFirst+(j+1)*M:ℕ):ℝ)-log ((cFirst+j*M:ℕ):ℝ):=by
       intro j _
       have h1:(0:ℝ)<((cFirst+j*M:ℕ):ℝ):=by positivity
       have h2:(0:ℝ)<((cFirst+(j+1)*M:ℕ):ℝ):=by positivity
       rw [← log_div h2.ne' h1.ne']
       have:=one_sub_inv_le_log_of_pos (div_pos h2 h1)
       rw [inv_div] at this
       have heq:1-((cFirst+j*M:ℕ):ℝ)/((cFirst+(j+1)*M:ℕ):ℝ) =(M:ℝ)/((cFirst+(j+1)*M:ℕ):ℝ):=by push_cast;field_simp;ring
       linarith
     have htel:∑ j∈range (k-1),(log ((cFirst+(j+1)*M:ℕ):ℝ)-log ((cFirst+j*M:ℕ):ℝ)) =log ((cFirst+(k-1)*M:ℕ):ℝ)-log (cFirst:ℝ):=by
       have:=sum_range_sub (fun j=>log ((cFirst+j*M:ℕ):ℝ)) (k-1)
       simpa using this
     have htail_le:(M:ℝ)*∑ j∈range (k-1),(1:ℝ)/((cFirst+(j+1)*M:ℕ):ℝ) ≤ log ((cFirst+(k-1)*M:ℕ):ℝ)-log (cFirst:ℝ):=by
       rw [← htel,mul_sum]
       refine sum_le_sum fun j hj=>?_
       have:=hstep j hj
       linarith [show (M:ℝ)*((1:ℝ)/((cFirst+(j+1)*M:ℕ):ℝ)) =(M:ℝ)/((cFirst+(j+1)*M:ℕ):ℝ) by ring]
     have hlog_top:log ((cFirst+(k-1)*M:ℕ):ℝ)≤log (B:ℝ) :=log_le_log (by positivity) (by exact_mod_cast hlast_le)
     have hlog_bot:log (A:ℝ)≤log (cFirst:ℝ) :=log_le_log hA_pos (by exact_mod_cast hcFirst_gt.le)
     have hlog_div:log ((B:ℝ)/(A:ℝ))=log (B:ℝ)-log (A:ℝ) :=log_div hB_pos.ne' hA_pos.ne'
     have htail_div:∑ j∈range (k-1),(1:ℝ)/((cFirst+(j+1)*M:ℕ):ℝ) ≤ log ((B:ℝ)/(A:ℝ))/(M:ℝ):=by rw [le_div_iff₀ hM_pos,mul_comm];linarith
     have hfirst:(1:ℝ)/(cFirst:ℝ)≤1/(A:ℝ) :=one_div_le_one_div_of_le hA_pos (by exact_mod_cast hcFirst_gt.le)
     linarith
noncomputable def cMoebius:ℝ :=∑' k:ℕ,(ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2
lemma abs_moebius_real_le_one (k:ℕ):|(ArithmeticFunction.moebius k:ℝ)|≤1:=by
 have h:|ArithmeticFunction.moebius k|≤1:=ArithmeticFunction.abs_moebius_le_one
 exact_mod_cast h
lemma summable_moebius_div_sq : Summable (fun k:ℕ=>(ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2):=by
 refine (Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded (fun k=>?_)
 rw [norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (k:ℝ))];exact div_le_div_of_nonneg_right (abs_moebius_real_le_one k) (sq_nonneg _)
lemma tsum_shift_tail (N:ℕ) (f:ℕ→ℝ) : (∑' k:ℕ,if N<k then f k else 0)=∑' k:ℕ,f (k+N+1):=by
 refine tsum_eq_tsum_of_ne_zero_bij (fun k=>(k:ℕ)+N+1) ?_ ?_ ?_
 · intro a b h;exact Subtype.ext (by dsimp only at h;omega)
 · intro k hk
   simp only [Function.mem_support,ne_eq] at hk
   have hlt:N<k:=by by_contra hle;apply hk;simp [hle]
   refine ⟨⟨k-(N+1),?_⟩,by dsimp only;omega⟩
   simp only [Function.mem_support,ne_eq]
   have heq:k-(N+1)+N+1=k:=by omega
   rw [heq];intro hz;apply hk;simp [hlt,hz]
 · intro k;simp [show N<(k:ℕ)+N+1 by omega]
lemma tsum_one_div_sq_tail_le (N:ℕ) (hN:1≤N) : ∑' k:ℕ,(if N<k then (1:ℝ)/(k:ℝ)^2 else 0)≤1/(N:ℝ):=by
 have htel_sum:HasSum (fun k:ℕ=>(1:ℝ)/((k+N:ℕ):ℝ)-1/((k+N+1:ℕ):ℝ)) (1/(N:ℝ)):=by
   rw [hasSum_iff_tendsto_nat_of_nonneg]
   · have hpart:∀ n:ℕ,∑ k∈range n,((1:ℝ)/((k+N:ℕ):ℝ)-1/((k+N+1:ℕ):ℝ)) =1/(N:ℝ)-1/((n+N:ℕ):ℝ):=by
       intro n
       have:=sum_range_sub' (fun k=>(1:ℝ)/((k+N:ℕ):ℝ)) n
       simpa [add_comm,add_left_comm,add_assoc] using this
     simp_rw [hpart]
     have hzero:Filter.Tendsto (fun n:ℕ=>(1:ℝ)/((n+N:ℕ):ℝ)) Filter.atTop (nhds (0:ℝ)):=by
       have h1:Filter.Tendsto (fun n:ℕ=>(1:ℝ)/((n:ℝ)+1)) Filter.atTop (nhds 0) :=tendsto_one_div_add_atTop_nhds_zero_nat
       have h2:=h1.comp (Filter.tendsto_add_atTop_nat (N-1))
       refine Filter.Tendsto.congr (fun n=>?_) h2
       dsimp only [Function.comp_apply]
       have hN1:((n+(N-1):ℕ):ℝ)+1=((n+N:ℕ):ℝ):=by
         have:n+(N-1)+1=n+N:=by omega
         exact_mod_cast this
       rw [hN1]
     simpa using tendsto_const_nhds.sub hzero
   · intro k
     have h1:(0:ℝ)<((k+N:ℕ):ℝ):=by positivity
     have h2:((k+N:ℕ):ℝ)≤((k+N+1:ℕ):ℝ):=by push_cast;linarith
     linarith [one_div_le_one_div_of_le h1 h2]
 rw [tsum_shift_tail N (fun k:ℕ=>(1:ℝ)/(k:ℝ)^2),← htel_sum.tsum_eq]
 apply Summable.tsum_le_tsum _ ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective (fun a b h=>by omega)) htel_sum.summable
 intro k
 have h1:(0:ℝ)<((k+N:ℕ):ℝ):=by positivity
 have h2:(0:ℝ)<((k+N+1:ℕ):ℝ):=by positivity
 have heq:(1:ℝ)/((k+N:ℕ):ℝ)-1/((k+N+1:ℕ):ℝ) =1/(((k+N:ℕ):ℝ)*((k+N+1:ℕ):ℝ)):=by push_cast;field_simp;ring
 rw [heq]
 apply one_div_le_one_div_of_le (by positivity)
 have:((k+N:ℕ):ℝ)≤((k+N+1:ℕ):ℝ):=by push_cast;linarith
 nlinarith
lemma cMoebius_bounds:(1/4:ℝ)≤ cMoebius∧cMoebius≤2:=by
 have hsplit:cMoebius =(∑ k∈range 3,(ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2) +∑' k:ℕ,(if 2<k then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0):=by
   unfold cMoebius
   have h1:=summable_moebius_div_sq.sum_add_tsum_compl (s:=range 3)
   rw [← h1]
   congr 1
   rw [show (∑' x:↥((range 3:Set ℕ)ᶜ),(ArithmeticFunction.moebius (x:ℕ):ℝ)/((x:ℕ):ℝ)^2) =∑' k:ℕ,((range 3:Set ℕ)ᶜ).indicator (fun k=>(ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2) k from (_root_.tsum_subtype ((range 3:Set ℕ)ᶜ) (fun k=>(ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2))]
   refine tsum_congr fun k=>?_
   by_cases hk:2<k
   · simp [Set.indicator,hk,show ¬ k<3 by omega]
   · simp [Set.indicator,hk,show k<3 by omega]
 have hhead:∑ k∈range 3,(ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2=3/4:=by
   simp only [sum_range_succ,range_zero,sum_empty,zero_add]
   have hm0:ArithmeticFunction.moebius 0=0:=by simp
   have hm1:ArithmeticFunction.moebius 1=1:=by simp
   have hm2:ArithmeticFunction.moebius 2=-1:=by simpa using ArithmeticFunction.moebius_apply_prime Nat.prime_two
   rw [hm0,hm1,hm2];norm_num
 have htail_abs:|∑' k:ℕ,(if 2<k then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0)|≤1/2:=by
   have hs1:Summable (fun k:ℕ=>if 2<k then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0) :=(Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded (fun k=>by
       split_ifs
       · rw [norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (k:ℝ))]
         exact div_le_div_of_nonneg_right (abs_moebius_real_le_one k) (sq_nonneg _)
       · simp)
   have hs2:Summable (fun k:ℕ=>if 2<k then (1:ℝ)/(k:ℝ)^2 else 0) :=(Real.summable_one_div_nat_pow.mpr one_lt_two).of_nonneg_of_le
       (fun k=>by split_ifs <;> positivity) (fun k=>by split_ifs;exact le_rfl;positivity)
   have hbound1:‖∑' k:ℕ,(if 2<k then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0)‖ ≤ ∑' k:ℕ,(if 2<k then (1:ℝ)/(k:ℝ)^2 else 0):=by
     calc ‖∑' k:ℕ,(if 2<k then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0)‖
         ≤ ∑' k:ℕ,‖if 2<k then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0‖ :=norm_tsum_le_tsum_norm hs1.norm
       _≤∑' k:ℕ,(if 2<k then (1:ℝ)/(k:ℝ)^2 else 0):=by
           apply hs1.norm.tsum_le_tsum _ hs2
           intro k
           by_cases hk:2<k
           · simp only [hk,↓reduceIte,norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (k:ℝ))]
             exact div_le_div_of_nonneg_right (abs_moebius_real_le_one k) (sq_nonneg _)
           · simp [hk]
   have htail2:∑' k:ℕ,(if 2<k then (1:ℝ)/(k:ℝ)^2 else 0)≤1/2:=by
     have h:=tsum_one_div_sq_tail_le 2 (by norm_num)
     simpa using h
   exact (norm_eq_abs _ ▸ hbound1).trans htail2
 rw [abs_le] at htail_abs
 constructor <;> linarith
lemma euler_F_step (M p:ℕ) (hp:p.Prime) (hMp:¬ p∣M) : (∑' k:ℕ,if Nat.Coprime k M then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0) =(1-1/(p:ℝ)^2) *(∑' k:ℕ,if Nat.Coprime k (p*M) then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0):=by
 let f:ℕ→ℝ:=fun k=>if Nat.Coprime k M then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0
 let g:ℕ→ℝ:=fun k=>if Nat.Coprime k (p*M) then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0
 have hf_sum:Summable f:=(Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded (fun k=>by
   dsimp only [f];split_ifs
   · rw [norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (k:ℝ))]
     exact div_le_div_of_nonneg_right (abs_moebius_real_le_one k) (sq_nonneg _)
   · simp)
 have hg_sum:Summable g:=(Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded (fun k=>by
   dsimp only [g];split_ifs
   · rw [norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (k:ℝ))]
     exact div_le_div_of_nonneg_right (abs_moebius_real_le_one k) (sq_nonneg _)
   · simp)
 have hdiff:∀ k:ℕ,f k-g k =
     if p∣k∧Nat.Coprime (k/p) (p*M) then
       -(1/(p:ℝ)^2)*g (k/p)
     else 0:=by
   intro k
   by_cases hM:Nat.Coprime k M
   · by_cases hpk:p∣k
     · have hnot:¬ Nat.Coprime k (p*M):=by
         intro hc
         have h1:p∣Nat.gcd k (p*M):=Nat.dvd_gcd hpk (dvd_mul_right p M)
         rw [hc.gcd_eq_one] at h1;exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
       obtain ⟨m,rfl⟩:=hpk
       have hm_div:p*m/p=m:=Nat.mul_div_cancel_left m hp.pos
       have hmM:Nat.Coprime m M:=(Nat.coprime_mul_iff_left.mp hM).2
       by_cases hpm:p∣m
       · have hnot2:¬ Nat.Coprime m (p*M):=by
           intro hc
           have h1:p∣Nat.gcd m (p*M):=Nat.dvd_gcd hpm (dvd_mul_right p M)
           rw [hc.gcd_eq_one] at h1;exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
         have hnsq:¬ Squarefree (p*m):=by
           obtain ⟨t,rfl⟩:=hpm
           intro hsf
           exact hp.not_isUnit (hsf p ⟨t,by ring⟩)
         dsimp only [f,g];rw [if_pos hM,if_neg hnot,sub_zero,hm_div,if_neg (fun h=>hnot2 h.2),ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq];simp
       · have hcop_pm:Nat.Coprime m p:=(hp.coprime_iff_not_dvd.mpr hpm).symm
         have hcop_full:Nat.Coprime m (p*M):=Nat.coprime_mul_iff_right.mpr ⟨hcop_pm,hmM⟩
         have hmu:ArithmeticFunction.moebius (p*m) =ArithmeticFunction.moebius p*ArithmeticFunction.moebius m :=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pm.symm
         dsimp only [f,g];rw [if_pos hM,if_neg hnot,sub_zero,hm_div,if_pos ⟨dvd_mul_right p m,hcop_full⟩,if_pos hcop_full,hmu,ArithmeticFunction.moebius_apply_prime hp];push_cast;ring
     · have hcop_p:Nat.Coprime k p:=(hp.coprime_iff_not_dvd.mpr hpk).symm
       have hcop_full:Nat.Coprime k (p*M):=Nat.coprime_mul_iff_right.mpr ⟨hcop_p,hM⟩
       dsimp only [f,g];rw [if_pos hM,if_pos hcop_full,sub_self,if_neg (fun h=>hpk h.1)]
   · have hnot:¬ Nat.Coprime k (p*M):=fun hc=>hM (Nat.coprime_mul_iff_right.mp hc).2
     have hnot2:¬ (p∣k∧Nat.Coprime (k/p) (p*M)):=by
       rintro ⟨hpk,hc⟩
       apply hM
       have hmM:Nat.Coprime (k/p) M:=(Nat.coprime_mul_iff_right.mp hc).2
       have hpM:Nat.Coprime p M:=hp.coprime_iff_not_dvd.mpr hMp
       rw [(Nat.mul_div_cancel' hpk).symm];exact Nat.coprime_mul_iff_left.mpr ⟨hpM,hmM⟩
     dsimp only [f,g];rw [if_neg hM,if_neg hnot,sub_self,if_neg hnot2]
 have htsum_sub:(∑' k:ℕ,f k)-(∑' k:ℕ,g k)=-(1/(p:ℝ)^2)*(∑' m:ℕ,g m):=by
   rw [← hf_sum.tsum_sub hg_sum];simp_rw [hdiff]
   have hmul_sum:(∑' k:ℕ,if p∣k∧Nat.Coprime (k/p) (p*M) then -(1/(p:ℝ)^2)*g (k/p) else 0) =∑' m:ℕ,-(1/(p:ℝ)^2)*g m:=by
     refine tsum_eq_tsum_of_ne_zero_bij (fun m=>p*(m:ℕ)) ?_ ?_ ?_
     · intro a b h;exact Subtype.ext (mul_right_injective₀ hp.ne_zero h)
     · intro k hk
       simp only [Function.mem_support,ne_eq] at hk
       have hpk:p∣k:=by by_contra hnp;apply hk;simp [hnp]
       obtain ⟨m,rfl⟩:=hpk
       have hm_div:p*m/p=m:=Nat.mul_div_cancel_left m hp.pos
       refine ⟨⟨m,?_⟩,rfl⟩
       simp only [Function.mem_support,ne_eq]
       intro hz;apply hk
       by_cases hm:Nat.Coprime m (p*M)
       · rw [if_pos ⟨dvd_mul_right p m,by rwa [hm_div]⟩,hm_div];exact hz
       · rw [if_neg (fun h=>hm (hm_div ▸ h.2))]
     · intro m
       have hdiv:p*(m:ℕ)/p=(m:ℕ):=Nat.mul_div_cancel_left (m:ℕ) hp.pos
       by_cases hm:Nat.Coprime (m:ℕ) (p*M)
       · rw [if_pos ⟨dvd_mul_right p _,by rwa [hdiv]⟩,hdiv]
       · rw [if_neg (fun h=>hm (hdiv ▸ h.2))]
         dsimp only [g];rw [if_neg hm,mul_zero]
   rw [hmul_sum,tsum_mul_left]
 linarith
lemma euler_F_eq (D:ℕ) (hD:Squarefree D) : (∑' k:ℕ,if Nat.Coprime k D then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0) =(∏ r∈D.primeFactors,(1-1/(r:ℝ)^2)⁻¹)*cMoebius:=by
 induction D using Nat.strongRecOn with
 | ind n ih =>
   by_cases hn0:n=0
   · subst hn0;exact absurd hD (by simp)
   by_cases hn1:n=1
   · subst hn1;simp [cMoebius]
   let p:=n.minFac
   have hp:p.Prime:=Nat.minFac_prime hn1
   have hpn:p∣n:=Nat.minFac_dvd n
   let M:=n/p
   have hn_eq:n=p*M:=(Nat.mul_div_cancel' hpn).symm
   have hMp:¬ p∣M:=by
     intro hdiv
     have:p*p∣n:=by rw [hn_eq];exact mul_dvd_mul_left p hdiv
     exact hp.not_isUnit (hD p this)
   have hsfM:Squarefree M:=hD.squarefree_of_dvd (hn_eq ▸ dvd_mul_left M p)
   have hM_lt:M<n:=Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
   have hM_ne:M≠0:=hsfM.ne_zero
   have hstep:=euler_F_step M p hp hMp
   rw [← hn_eq] at hstep
   have hih:=ih M hM_lt hsfM
   have hne:(1-1/(p:ℝ)^2)≠0:=by
     have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
     have:(1:ℝ)/(p:ℝ)^2≤1/4:=by apply one_div_le_one_div_of_le (by norm_num);nlinarith
     linarith
   have hpf:n.primeFactors=insert p M.primeFactors:=by
     rw [hn_eq,Nat.primeFactors_mul hp.ne_zero hM_ne,hp.primeFactors];simp
   have hp_not_mem:p∉M.primeFactors:=by rw [Nat.mem_primeFactors];intro h;exact hMp h.2.1
   rw [hpf,prod_insert hp_not_mem]
   have heq:(∑' k:ℕ,if Nat.Coprime k n then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0) =(1-1/(p:ℝ)^2)⁻¹*(∑' k:ℕ,if Nat.Coprime k M then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0):=by rw [hstep];field_simp
   rw [heq,hih,mul_assoc]
lemma euler_G_step (D D1 p:ℕ) (hD:Squarefree D) (hp:p.Prime) (hpD1:p∣D1) (hD1D:D1∣D) : (∑' k:ℕ,if Nat.Coprime k (D/D1) then (ArithmeticFunction.moebius k:ℝ)/((k:ℝ)*(Nat.lcm k D:ℝ)) else 0) =(1-1/(p:ℝ)) *(∑' k:ℕ,if Nat.Coprime k (D/(D1/p)) then (ArithmeticFunction.moebius k:ℝ)/((k:ℝ)*(Nat.lcm k D:ℝ)) else 0):=by
 let D2:=D/D1
 let D1':=D1/p
 have hD1_eq:D1=p*D1':=(Nat.mul_div_cancel' hpD1).symm
 have hD_eq:D=D1*D2:=(Nat.mul_div_cancel' hD1D).symm
 have hD2'_eq:D/D1'=p*D2:=by
   have h1:D=D1'*(p*D2):=by rw [hD_eq,hD1_eq];ring
   have hD1'_ne:D1'≠0:=by
     intro h0;rw [h0,mul_zero] at hD1_eq;exact hD.ne_zero (by rw [hD_eq,hD1_eq,zero_mul])
   rw [h1,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hD1'_ne)]
 rw [hD2'_eq]
 have hpD2:¬ p∣D2:=by
   intro hdiv
   have:p*p∣D:=by
     rw [hD_eq,hD1_eq]
     obtain ⟨t,ht⟩:=hdiv
     exact ⟨D1'*t,by rw [ht];ring⟩
   exact hp.not_isUnit (hD p this)
 have hpD:p∣D:=hpD1.trans hD1D
 let f:ℕ→ℝ:=fun k=>if Nat.Coprime k D2 then
     (ArithmeticFunction.moebius k:ℝ)/((k:ℝ)*(Nat.lcm k D:ℝ)) else 0
 let g:ℕ→ℝ:=fun k=>if Nat.Coprime k (p*D2) then
     (ArithmeticFunction.moebius k:ℝ)/((k:ℝ)*(Nat.lcm k D:ℝ)) else 0
 have hdom:∀ k:ℕ,‖(ArithmeticFunction.moebius k:ℝ)/((k:ℝ)*(Nat.lcm k D:ℝ))‖ ≤ (1:ℝ)/(k:ℝ)^2:=by
   intro k
   by_cases hk:k=0
   · simp [hk]
   rw [norm_eq_abs,abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤(k:ℝ)*(Nat.lcm k D:ℝ))]
   have hmu:=abs_moebius_real_le_one k
   have hlcm_ge:(k:ℝ)≤(Nat.lcm k D:ℝ):=by
     exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hD.ne_zero))
       (Nat.dvd_lcm_left k D)
   calc |(ArithmeticFunction.moebius k:ℝ)|/((k:ℝ)*(Nat.lcm k D:ℝ))
       ≤ 1/((k:ℝ)*(Nat.lcm k D:ℝ)):=div_le_div_of_nonneg_right hmu (by positivity)
     _≤1/(k:ℝ)^2:=by
         apply one_div_le_one_div_of_le (by positivity)
         have hk_pos:(0:ℝ)<(k:ℝ):=by positivity
         nlinarith
 have hf_sum:Summable f:=(Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded (fun k=>by
   dsimp only [f];split_ifs
   · exact hdom k
   · simp)
 have hg_sum:Summable g:=(Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded (fun k=>by
   dsimp only [g];split_ifs
   · exact hdom k
   · simp)
 have hdiff:∀ k:ℕ,f k-g k =
     if p∣k∧Nat.Coprime (k/p) (p*D2) then -(1/(p:ℝ))*g (k/p) else 0:=by
   intro k
   by_cases hM:Nat.Coprime k D2
   · by_cases hpk:p∣k
     · have hnot:¬ Nat.Coprime k (p*D2):=by
         intro hc
         have h1:p∣Nat.gcd k (p*D2):=Nat.dvd_gcd hpk (dvd_mul_right p D2)
         rw [hc.gcd_eq_one] at h1;exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
       obtain ⟨m,rfl⟩:=hpk
       have hm_div:p*m/p=m:=Nat.mul_div_cancel_left m hp.pos
       have hmM:Nat.Coprime m D2:=(Nat.coprime_mul_iff_left.mp hM).2
       by_cases hpm:p∣m
       · have hnot2:¬ Nat.Coprime m (p*D2):=by
           intro hc
           have h1:p∣Nat.gcd m (p*D2):=Nat.dvd_gcd hpm (dvd_mul_right p D2)
           rw [hc.gcd_eq_one] at h1;exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
         have hnsq:¬ Squarefree (p*m):=by
           obtain ⟨t,rfl⟩:=hpm
           intro hsf;exact hp.not_isUnit (hsf p ⟨t,by ring⟩)
         dsimp only [f,g];rw [if_pos hM,if_neg hnot,sub_zero,hm_div,if_neg (fun h=>hnot2 h.2),ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq];simp
       · have hcop_pm:Nat.Coprime m p:=(hp.coprime_iff_not_dvd.mpr hpm).symm
         have hcop_full:Nat.Coprime m (p*D2):=Nat.coprime_mul_iff_right.mpr ⟨hcop_pm,hmM⟩
         have hmu:ArithmeticFunction.moebius (p*m) =ArithmeticFunction.moebius p*ArithmeticFunction.moebius m :=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pm.symm
         have hlcm:Nat.lcm (p*m) D=Nat.lcm m D:=by
           apply Nat.dvd_antisymm
           · exact Nat.lcm_dvd (by
               have hcop':Nat.Coprime p m:=hcop_pm.symm
               exact hcop'.mul_dvd_of_dvd_of_dvd (hpD.trans (Nat.dvd_lcm_right m D)) (Nat.dvd_lcm_left m D))
               (Nat.dvd_lcm_right m D)
           · exact Nat.lcm_dvd ((dvd_mul_left m p).trans (Nat.dvd_lcm_left (p*m) D))
               (Nat.dvd_lcm_right (p*m) D)
         dsimp only [f,g];rw [if_pos hM,if_neg hnot,sub_zero,hm_div,if_pos ⟨dvd_mul_right p m,hcop_full⟩,if_pos hcop_full,hmu,ArithmeticFunction.moebius_apply_prime hp,hlcm];push_cast;ring
     · have hcop_p:Nat.Coprime k p:=(hp.coprime_iff_not_dvd.mpr hpk).symm
       have hcop_full:Nat.Coprime k (p*D2):=Nat.coprime_mul_iff_right.mpr ⟨hcop_p,hM⟩
       dsimp only [f,g];rw [if_pos hM,if_pos hcop_full,sub_self,if_neg (fun h=>hpk h.1)]
   · have hnot:¬ Nat.Coprime k (p*D2):=fun hc=>hM (Nat.coprime_mul_iff_right.mp hc).2
     have hnot2:¬ (p∣k∧Nat.Coprime (k/p) (p*D2)):=by
       rintro ⟨hpk,hc⟩
       apply hM
       have hmM:Nat.Coprime (k/p) D2:=(Nat.coprime_mul_iff_right.mp hc).2
       have hpM:Nat.Coprime p D2:=hp.coprime_iff_not_dvd.mpr hpD2
       rw [(Nat.mul_div_cancel' hpk).symm];exact Nat.coprime_mul_iff_left.mpr ⟨hpM,hmM⟩
     dsimp only [f,g];rw [if_neg hM,if_neg hnot,sub_self,if_neg hnot2]
 have htsum_sub:(∑' k:ℕ,f k)-(∑' k:ℕ,g k)=-(1/(p:ℝ))*(∑' m:ℕ,g m):=by
   rw [← hf_sum.tsum_sub hg_sum];simp_rw [hdiff]
   have hmul_sum:(∑' k:ℕ,if p∣k∧Nat.Coprime (k/p) (p*D2) then -(1/(p:ℝ))*g (k/p) else 0) =∑' m:ℕ,-(1/(p:ℝ))*g m:=by
     refine tsum_eq_tsum_of_ne_zero_bij (fun m=>p*(m:ℕ)) ?_ ?_ ?_
     · intro a b h;exact Subtype.ext (mul_right_injective₀ hp.ne_zero h)
     · intro k hk
       simp only [Function.mem_support,ne_eq] at hk
       have hpk:p∣k:=by by_contra hnp;apply hk;simp [hnp]
       obtain ⟨m,rfl⟩:=hpk
       have hm_div:p*m/p=m:=Nat.mul_div_cancel_left m hp.pos
       refine ⟨⟨m,?_⟩,rfl⟩
       simp only [Function.mem_support,ne_eq]
       intro hz;apply hk
       by_cases hm:Nat.Coprime m (p*D2)
       · rw [if_pos ⟨dvd_mul_right p m,by rwa [hm_div]⟩,hm_div];exact hz
       · rw [if_neg (fun h=>hm (hm_div ▸ h.2))]
     · intro m
       have hdiv:p*(m:ℕ)/p=(m:ℕ):=Nat.mul_div_cancel_left (m:ℕ) hp.pos
       by_cases hm:Nat.Coprime (m:ℕ) (p*D2)
       · rw [if_pos ⟨dvd_mul_right p _,by rwa [hdiv]⟩,hdiv]
       · rw [if_neg (fun h=>hm (hdiv ▸ h.2))]
         dsimp only [g];rw [if_neg hm,mul_zero]
   rw [hmul_sum,tsum_mul_left]
 linarith
lemma euler_G_eq (D D1:ℕ) (hD:Squarefree D) (hD1:D1∣D) : (∑' k:ℕ,if Nat.Coprime k (D/D1) then (ArithmeticFunction.moebius k:ℝ)/((k:ℝ)*(Nat.lcm k D:ℝ)) else 0) =((totient D1:ℝ)/(D1:ℝ))*(1/(D:ℝ)) *(∏ r∈D.primeFactors,(1-1/(r:ℝ)^2)⁻¹)*cMoebius:=by
 induction D1 using Nat.strongRecOn with
 | ind d ih =>
   have hd_sf:Squarefree d:=hD.squarefree_of_dvd hD1
   by_cases hd0:d=0
   · subst hd0;exact absurd hd_sf (by simp)
   by_cases hd1:d=1
   · subst hd1
     simp only [Nat.div_one,Nat.totient_one,Nat.cast_one,div_one,one_mul]
     have hcongr:(∑' k:ℕ,if Nat.Coprime k D then (ArithmeticFunction.moebius k:ℝ)/((k:ℝ)*(Nat.lcm k D:ℝ)) else 0) =(1/(D:ℝ))*(∑' k:ℕ,if Nat.Coprime k D then (ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2 else 0):=by
       rw [← tsum_mul_left]
       refine tsum_congr fun k=>?_
       split_ifs with hcop
       · rw [hcop.lcm_eq_mul];push_cast;ring
       · ring
     rw [hcongr,euler_F_eq D hD];ring
   let p:=d.minFac
   have hp:p.Prime:=Nat.minFac_prime hd1
   have hpd:p∣d:=Nat.minFac_dvd d
   let d':=d/p
   have hd_eq:d=p*d':=(Nat.mul_div_cancel' hpd).symm
   have hd'_lt:d'<d:=Nat.div_lt_self (Nat.pos_of_ne_zero hd0) hp.one_lt
   have hd'_dvd:d'∣D:=(hd_eq ▸ dvd_mul_left d' p).trans hD1
   have hpd':¬ p∣d':=by
     intro hdiv
     have:p*p∣d:=by rw [hd_eq];exact mul_dvd_mul_left p hdiv
     exact hp.not_isUnit (hd_sf p this)
   have hcop_pd':Nat.Coprime p d':=hp.coprime_iff_not_dvd.mpr hpd'
   have hstep:=euler_G_step D d p hD hp hpd hD1
   rw [hstep,ih d' hd'_lt hd'_dvd]
   have htot:(totient d:ℝ)/(d:ℝ)=(1-1/(p:ℝ))*((totient d':ℝ)/(d':ℝ)):=by
     rw [hd_eq,Nat.totient_mul hcop_pd',Nat.totient_prime hp]
     have hp_pos:(p:ℝ)≠0:=by exact_mod_cast hp.ne_zero
     have hp1:((p-1:ℕ):ℝ)=(p:ℝ)-1:=by rw [Nat.cast_sub hp.one_le];simp
     push_cast;rw [hp1];field_simp
   rw [htot];ring
lemma totient_div_eq_sum_moebius (c:ℕ) (hc:1≤ c) : (totient c:ℝ)/(c:ℝ) =∑ k∈c.divisors,(ArithmeticFunction.moebius k:ℝ)/(k:ℝ):=by
 have hinv:=(ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (f:=fun n=>(totient n:ℤ)) (g:=fun n=>(n:ℤ))).mp (fun n _=>by rw [← Nat.cast_sum,Nat.sum_totient]) c (by omega)
 have h1:(totient c:ℤ)=∑ k∈c.divisors,ArithmeticFunction.moebius k*((c/k:ℕ):ℤ):=by
   rw [← hinv,Nat.sum_divisorsAntidiagonal (f:=fun d e=>ArithmeticFunction.moebius d • (e:ℤ))]
   refine sum_congr rfl fun k _=>by rw [zsmul_eq_mul,Int.cast_id]
 have h2:(totient c:ℝ)=∑ k∈c.divisors,(ArithmeticFunction.moebius k:ℝ)*((c:ℝ)/(k:ℝ)):=by
   have h1':(totient c:ℝ)=∑ k∈c.divisors,(ArithmeticFunction.moebius k:ℝ)*((c/k:ℕ):ℝ):=by
     rw [← Int.cast_natCast (R:=ℝ),h1];push_cast;rfl
   rw [h1']
   refine sum_congr rfl fun k hk=>?_
   have hkd:k∣c:=Nat.dvd_of_mem_divisors hk
   rw [Nat.cast_div hkd (by exact_mod_cast (Nat.pos_of_mem_divisors hk).ne')]
 rw [h2,sum_div]
 refine sum_congr rfl fun k _=>?_
 have hc_ne:(c:ℝ)≠0:=by positivity
 field_simp
lemma sum_totient_div_sq_ap (C_small R D:ℕ) (hC:1≤C_small) (hCR:C_small≤R) (hD:Squarefree D) (c0:ZMod D) :
   let D1:=Nat.gcd c0.val D
   let S:=(Ioc C_small R).filter (fun c:ℕ=>(c:ZMod D)=c0)
   |∑ c∈S,(totient c:ℝ)/((c:ℝ)^2) - ((totient D1:ℝ)/(D1:ℝ))*(1/(D:ℝ)) *(∏ r∈D.primeFactors,(1-1/(r:ℝ)^2)⁻¹)*cMoebius *log ((R:ℝ)/(C_small:ℝ))| ≤ (log (R:ℝ)+1)/(C_small:ℝ)+2*log ((R:ℝ)/(C_small:ℝ))/(R:ℝ):=by
 classical
 have:NeZero D:=⟨hD.ne_zero⟩
 intro D1 S
 let D2:=D/D1
 have hD1D:D1∣D:=Nat.gcd_dvd_right c0.val D
 have hR1:1≤R:=hC.trans hCR
 have hswap:∑ c∈S,(totient c:ℝ)/((c:ℝ)^2) =∑ k∈Icc 1 R,((ArithmeticFunction.moebius k:ℝ)/(k:ℝ)) *∑ c∈S.filter (fun c:ℕ=>k∣c),(1:ℝ)/(c:ℝ):=by
   have hstep1:∑ c∈S,(totient c:ℝ)/((c:ℝ)^2) =∑ c∈S,∑ k∈Icc 1 R,
         if k∣c then ((ArithmeticFunction.moebius k:ℝ)/(k:ℝ))*((1:ℝ)/(c:ℝ)) else 0:=by
     refine sum_congr rfl fun c hc=>?_
     have hc_mem:=mem_Ioc.mp (mem_filter.mp hc).1
     have hc1:1≤ c:=by omega
     have htot:=totient_div_eq_sum_moebius c hc1
     have hdiv:(totient c:ℝ)/(c:ℝ)^2=((totient c:ℝ)/(c:ℝ))*(1/(c:ℝ)):=by ring
     rw [hdiv,htot,sum_mul,← sum_filter]
     refine sum_congr ?_ (fun _ _=>rfl)
     ext k
     simp only [Nat.mem_divisors,mem_filter,mem_Icc]
     constructor
     · rintro ⟨hkd,hcn⟩
       have hkpos:1≤k:=Nat.pos_of_dvd_of_pos hkd (by omega)
       have hkle:k≤R:=(Nat.le_of_dvd (by omega) hkd).trans hc_mem.2
       exact ⟨⟨hkpos,hkle⟩,hkd⟩
     · rintro ⟨_,hkd⟩
       exact ⟨hkd,by omega⟩
   rw [hstep1,sum_comm]
   refine sum_congr rfl fun k _=>?_
   rw [← sum_filter,mul_sum]
 let Gterm:ℕ→ℝ:=fun k=>if Nat.Coprime k D2 then
     (ArithmeticFunction.moebius k:ℝ)/((k:ℝ)*(Nat.lcm k D:ℝ)) else 0
 have hk_bound:∀ k∈Icc 1 R,
     |((ArithmeticFunction.moebius k:ℝ)/(k:ℝ))*(∑ c∈S.filter (fun c:ℕ=>k∣c),(1:ℝ)/(c:ℝ)) - Gterm k*log ((R:ℝ)/(C_small:ℝ))|≤(1/(k:ℝ))*(1/(C_small:ℝ)):=by
   intro k hk
   have hk1:1≤k:=(mem_Icc.mp hk).1
   have hmu:=abs_moebius_real_le_one k
   by_cases hcop:Nat.Coprime k D2
   ·
     have hgcd_dvd:Nat.gcd k D∣c0.val:=by
       have hgcd_dvd_D1:Nat.gcd k D∣D1:=by
         have h1:Nat.gcd k D∣D1*D2:=(Nat.mul_div_cancel' hD1D).symm ▸ Nat.gcd_dvd_right k D
         have h2:Nat.Coprime (Nat.gcd k D) D2:=hcop.coprime_dvd_left (Nat.gcd_dvd_left k D)
         exact h2.dvd_of_dvd_mul_right h1
       exact hgcd_dvd_D1.trans (Nat.gcd_dvd_left c0.val D)
     let M:=Nat.lcm k D
     have hM_pos:1≤M:=Nat.lcm_pos (by omega) (Nat.pos_of_ne_zero hD.ne_zero)
     have:NeZero M:=⟨by omega⟩
     have hex:∃ cStar:ZMod M,∀ c:ℕ,((c:ZMod D)=c0∧k∣c)↔(c:ZMod M)=cStar:=by
       obtain ⟨x,hx⟩:=hgcd_dvd
       let a:=Nat.gcdA k D
       let b:=Nat.gcdB k D
       have hbez:(Nat.gcd k D:ℤ)=(k:ℤ)*a+(D:ℤ)*b:=Nat.gcd_eq_gcd_ab k D
       let sol_int:ℤ:=(k:ℤ)*a*(x:ℤ)
       refine ⟨(sol_int:ZMod M),fun c=>?_⟩
       constructor
       · rintro ⟨hcD,hkc⟩
         have hd1:(D:ℤ)∣((c:ℤ)-sol_int):=by
           have h1:(D:ℤ)∣((c:ℤ)-(c0.val:ℤ)):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,hcD,ZMod.natCast_zmod_val,sub_self]
           have h2:(c0.val:ℤ)-sol_int=(D:ℤ)*(b*(x:ℤ)):=by
             have hx':(c0.val:ℤ)=(Nat.gcd k D:ℤ)*(x:ℤ):=by exact_mod_cast hx
             dsimp only [sol_int];rw [hx',hbez];ring
           have h3:(D:ℤ)∣((c0.val:ℤ)-sol_int):=⟨b*(x:ℤ),h2⟩
           have h4:(c:ℤ)-sol_int=((c:ℤ)-(c0.val:ℤ))+((c0.val:ℤ)-sol_int):=by ring
           rw [h4];exact dvd_add h1 h3
         have hd2:(k:ℤ)∣((c:ℤ)-sol_int):=by
           have hkc':(k:ℤ)∣(c:ℤ):=by exact_mod_cast hkc
           have hks:(k:ℤ)∣sol_int:=⟨a*(x:ℤ),by dsimp only [sol_int];ring⟩
           exact dvd_sub hkc' hks
         have hdm:(M:ℤ)∣((c:ℤ)-sol_int):=by
           have hdiv:M∣((c:ℤ)-sol_int).natAbs :=Nat.lcm_dvd (Int.natCast_dvd.mp hd2) (Int.natCast_dvd.mp hd1)
           exact Int.natCast_dvd.mpr hdiv
         rw [← sub_eq_zero]
         have:=(ZMod.intCast_zmod_eq_zero_iff_dvd ((c:ℤ)-sol_int) M).mpr hdm
         simpa using this
       · intro hcM
         have hdm:(M:ℤ)∣((c:ℤ)-sol_int):=by
           rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp [hcM]
         constructor
         · have hdD:(D:ℤ)∣((c:ℤ)-sol_int) :=(show (D:ℤ)∣(M:ℤ) by exact_mod_cast Nat.dvd_lcm_right k D).trans hdm
           have h2:(c0.val:ℤ)-sol_int=(D:ℤ)*(b*(x:ℤ)):=by
             have hx':(c0.val:ℤ)=(Nat.gcd k D:ℤ)*(x:ℤ):=by exact_mod_cast hx
             dsimp only [sol_int];rw [hx',hbez];ring
           have h1:(D:ℤ)∣((c:ℤ)-(c0.val:ℤ)):=by
             have:(c:ℤ)-(c0.val:ℤ)=((c:ℤ)-sol_int)-((c0.val:ℤ)-sol_int):=by ring
             rw [this];exact dvd_sub hdD ⟨b*(x:ℤ),h2⟩
           have hz:=(ZMod.intCast_zmod_eq_zero_iff_dvd ((c:ℤ)-(c0.val:ℤ)) D).mpr h1
           have hz':(c:ZMod D)-c0=0:=by simpa [ZMod.natCast_zmod_val] using hz
           exact sub_eq_zero.mp hz'
         · have hdk:(k:ℤ)∣((c:ℤ)-sol_int) :=(show (k:ℤ)∣(M:ℤ) by exact_mod_cast Nat.dvd_lcm_left k D).trans hdm
           have hks:(k:ℤ)∣sol_int:=⟨a*(x:ℤ),by dsimp only [sol_int];ring⟩
           have hkc':(k:ℤ)∣(c:ℤ):=by
             have:(c:ℤ)=((c:ℤ)-sol_int)+sol_int:=by ring
             rw [this];exact dvd_add hdk hks
           exact_mod_cast hkc'
     obtain ⟨cStar,hcStar⟩:=hex
     have hfilt:S.filter (fun c:ℕ=>k∣c) =(Ioc C_small R).filter (fun c:ℕ=>(c:ZMod M)=cStar):=by
       ext c
       simp only [S,mem_filter,and_assoc];exact and_congr_right fun _=>hcStar c
     rw [hfilt]
     have hap:=harmonic_ap_bound C_small R M hC hCR hM_pos cStar
     have hfactor:((ArithmeticFunction.moebius k:ℝ)/(k:ℝ)) *(∑ c∈(Ioc C_small R).filter (fun c:ℕ=>(c:ZMod M)=cStar),(1:ℝ)/(c:ℝ)) - Gterm k*log ((R:ℝ)/(C_small:ℝ)) =((ArithmeticFunction.moebius k:ℝ)/(k:ℝ)) *((∑ c∈(Ioc C_small R).filter (fun c:ℕ=>(c:ZMod M)=cStar),(1:ℝ)/(c:ℝ)) - log ((R:ℝ)/(C_small:ℝ))/(M:ℝ)):=by dsimp only [Gterm,M];rw [if_pos hcop];ring
     rw [hfactor,abs_mul,abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤(k:ℝ))]
     exact mul_le_mul (div_le_div_of_nonneg_right hmu (by positivity)) hap (abs_nonneg _) (by positivity)
   ·
     have hemp:S.filter (fun c:ℕ=>k∣c)=∅:=by
       rw [eq_empty_iff_forall_notMem]
       intro c hc;simp only [S,mem_filter] at hc
       apply hcop
       rw [Nat.coprime_iff_gcd_eq_one]
       by_contra hne
       let q:=(Nat.gcd k D2).minFac
       have hq:q.Prime:=Nat.minFac_prime hne
       have hqk:q∣k:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_left k D2)
       have hqD2:q∣D2:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right k D2)
       have hqD:q∣D:=hqD2.trans (Nat.div_dvd_of_dvd hD1D)
       have hqc:q∣c:=hqk.trans hc.2
       have hqc0:q∣c0.val:=by
         have h1:(D:ℤ)∣((c:ℤ)-(c0.val:ℤ)):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,hc.1.2,ZMod.natCast_zmod_val,sub_self]
         have hqZ:(q:ℤ)∣((c:ℤ)-(c0.val:ℤ)):=(by exact_mod_cast hqD:(q:ℤ)∣D).trans h1
         have hqcZ:(q:ℤ)∣(c:ℤ):=by exact_mod_cast hqc
         have hsub:(q:ℤ)∣(c0.val:ℤ):=by
           have:=dvd_sub hqcZ hqZ;simpa using this
         exact_mod_cast hsub
       have hqD1:q∣D1:=Nat.dvd_gcd hqc0 hqD
       have hq2D:q*q∣D:=by
         rw [← Nat.mul_div_cancel' hD1D];exact mul_dvd_mul hqD1 hqD2
       exact hq.not_isUnit (hD q hq2D)
     simp [hemp,Gterm,hcop];positivity
 have hmain_eq:((totient D1:ℝ)/(D1:ℝ))*(1/(D:ℝ)) *(∏ r∈D.primeFactors,(1-1/(r:ℝ)^2)⁻¹)*cMoebius=∑' k:ℕ,Gterm k :=(euler_G_eq D D1 hD hD1D).symm
 rw [hswap,hmain_eq]
 have hG_dom:∀ k:ℕ,‖Gterm k‖≤(1:ℝ)/(k:ℝ)^2:=by
   intro k;dsimp only [Gterm];split_ifs
   · by_cases hk:k=0
     · simp [hk]
     · rw [norm_eq_abs,abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤(k:ℝ)*(Nat.lcm k D:ℝ))]
       have hmu:=abs_moebius_real_le_one k
       have hlcm_ge:(k:ℝ)≤(Nat.lcm k D:ℝ):=by
         exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hD.ne_zero))
           (Nat.dvd_lcm_left k D)
       calc |(ArithmeticFunction.moebius k:ℝ)|/((k:ℝ)*(Nat.lcm k D:ℝ))
           ≤ 1/((k:ℝ)*(Nat.lcm k D:ℝ)):=div_le_div_of_nonneg_right hmu (by positivity)
         _≤1/(k:ℝ)^2:=by
             apply one_div_le_one_div_of_le (by positivity)
             have hk_pos:(0:ℝ)<(k:ℝ):=by positivity
             nlinarith
   · simp
 have hG_summ:Summable Gterm:=(Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded hG_dom
 have hsplit_tsum:∑' k:ℕ,Gterm k =(∑ k∈Icc 1 R,Gterm k)+∑' k:ℕ,if R<k then Gterm k else 0:=by
   have h1:=hG_summ.sum_add_tsum_compl (s:=range (R+1))
   have hG0:Gterm 0=0:=by simp [Gterm]
   have hhead:∑ k∈range (R+1),Gterm k=∑ k∈Icc 1 R,Gterm k:=by
     rw [sum_range_succ',hG0,add_zero]
     have hIcc:Icc 1 R=(range R).image (·+1):=by
       ext x;simp only [mem_Icc,Finset.mem_image,mem_range]
       constructor
       · intro hx;exact ⟨x-1,by omega,by omega⟩
       · rintro ⟨a,ha,rfl⟩;omega
     rw [hIcc,sum_image (by intro a _ b _ h;dsimp only at h;omega)]
   rw [← hhead,← h1]
   congr 1
   rw [show (∑' x:↥((range (R+1):Set ℕ)ᶜ),Gterm (x:ℕ)) =∑' k:ℕ,((range (R+1):Set ℕ)ᶜ).indicator Gterm k from _root_.tsum_subtype _ _]
   refine tsum_congr fun k=>?_
   by_cases hk:R<k
   · simp [Set.indicator,hk]
   · simp [Set.indicator,hk]
 have hlog_nn:0≤log ((R:ℝ)/(C_small:ℝ)):=by
   apply log_nonneg
   rw [one_le_div (by positivity)];exact_mod_cast hCR
 have htail_le:|∑' k:ℕ,if R<k then Gterm k else 0|≤2/(R:ℝ):=by
   have hs1:Summable (fun k:ℕ=>if R<k then Gterm k else 0) :=(Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded (fun k=>by
       split_ifs
       · exact hG_dom k
       · simp)
   have hs2:Summable (fun k:ℕ=>if R<k then (1:ℝ)/(k:ℝ)^2 else 0) :=(Real.summable_one_div_nat_pow.mpr one_lt_two).of_nonneg_of_le
       (fun k=>by split_ifs <;> positivity) (fun k=>by split_ifs;exact le_rfl;positivity)
   calc |∑' k:ℕ,if R<k then Gterm k else 0|
       = ‖∑' k:ℕ,if R<k then Gterm k else 0‖:=(norm_eq_abs _).symm
     _≤∑' k:ℕ,‖if R<k then Gterm k else 0‖:=norm_tsum_le_tsum_norm hs1.norm
     _≤∑' k:ℕ,if R<k then (1:ℝ)/(k:ℝ)^2 else 0:=by
         apply hs1.norm.tsum_le_tsum _ hs2
         intro k
         split_ifs with hk
         · exact hG_dom k
         · simp
     _≤1/(R:ℝ):=tsum_one_div_sq_tail_le R hR1
     _≤2/(R:ℝ):=div_le_div_of_nonneg_right (by norm_num) (by positivity)
 have hpart1:|∑ k∈Icc 1 R,(((ArithmeticFunction.moebius k:ℝ)/(k:ℝ)) *∑ c∈S.filter (fun c:ℕ=>k∣c),(1:ℝ)/(c:ℝ) - Gterm k*log ((R:ℝ)/(C_small:ℝ)))|≤(log (R:ℝ)+1)/(C_small:ℝ):=by
   calc |∑ k∈Icc 1 R,_|
       ≤ ∑ k∈Icc 1 R,|_|:=abs_sum_le_sum_abs _ _
     _≤∑ k∈Icc 1 R,(1/(k:ℝ))*(1/(C_small:ℝ)) :=sum_le_sum fun k hk=>hk_bound k hk
     _=(∑ k∈Icc 1 R,(1:ℝ)/(k:ℝ))/(C_small:ℝ):=by rw [← sum_mul];ring
     _≤(log (R:ℝ)+1)/(C_small:ℝ) :=div_le_div_of_nonneg_right (harmonic_le_log_add_one R hR1) (by positivity)
 rw [hsplit_tsum,add_mul,sum_mul]
 have htri:|∑ k∈Icc 1 R,((ArithmeticFunction.moebius k:ℝ)/(k:ℝ)) *(∑ c∈S.filter (fun c:ℕ=>k∣c),(1:ℝ)/(c:ℝ)) - ((∑ k∈Icc 1 R,Gterm k*log ((R:ℝ)/(C_small:ℝ))) +(∑' k:ℕ,if R<k then Gterm k else 0)*log ((R:ℝ)/(C_small:ℝ)))| ≤
     |∑ k∈Icc 1 R,(((ArithmeticFunction.moebius k:ℝ)/(k:ℝ)) *(∑ c∈S.filter (fun c:ℕ=>k∣c),(1:ℝ)/(c:ℝ)) - Gterm k*log ((R:ℝ)/(C_small:ℝ)))| +
     |(∑' k:ℕ,if R<k then Gterm k else 0)*log ((R:ℝ)/(C_small:ℝ))|:=by
   rw [sum_sub_distrib]
   set X:=∑ k∈Icc 1 R,((ArithmeticFunction.moebius k:ℝ)/(k:ℝ)) *(∑ c∈S.filter (fun c:ℕ=>k∣c),(1:ℝ)/(c:ℝ))
   set Y:=∑ k∈Icc 1 R,Gterm k*log ((R:ℝ)/(C_small:ℝ))
   set Z:=(∑' k:ℕ,if R<k then Gterm k else 0)*log ((R:ℝ)/(C_small:ℝ))
   have heq:X-(Y+Z)=(X-Y)-Z:=by ring
   rw [heq];exact abs_sub (X-Y) Z
 calc _≤(log (R:ℝ)+1)/(C_small:ℝ) +
         |∑' k:ℕ,if R<k then Gterm k else 0| *log ((R:ℝ)/(C_small:ℝ)):=by
         rw [abs_mul,abs_of_nonneg hlog_nn] at htri;linarith
   _≤(log (R:ℝ)+1)/(C_small:ℝ)+(2/(R:ℝ))*log ((R:ℝ)/(C_small:ℝ)):=by linarith [mul_le_mul_of_nonneg_right htail_le hlog_nn]
   _=(log (R:ℝ)+1)/(C_small:ℝ)+2*log ((R:ℝ)/(C_small:ℝ))/(R:ℝ):=by ring
lemma eUnit_mul_self (q:ℕ) (hq:0<q) (k:ℤ):eUnit q ((q:ℤ)*k)=1:=by
 unfold eUnit
 have hq0:(q:ℂ)≠0:=by exact_mod_cast hq.ne'
 have heq:2*↑pi*Complex.I*((q:ℤ)*k:ℤ)/(q:ℂ)=(k:ℂ)*(2*↑pi*Complex.I):=by push_cast;field_simp
 rw [heq,Complex.exp_int_mul_two_pi_mul_I]
lemma eUnit_eq_of_dvd (q:ℕ) (hq:0<q) (x y:ℤ) (h:(q:ℤ)∣(x-y)) : eUnit q x=eUnit q y:=by
 obtain ⟨k,hk⟩:=h
 have hx:x=y+(q:ℤ)*k:=by linarith
 rw [hx,eUnit_add,eUnit_mul_self q hq k,mul_one]
lemma eUnit_mul_right (q d:ℕ) (hd:0<d) (x:ℤ) : eUnit (q*d) ((d:ℤ)*x)=eUnit q x:=by
 unfold eUnit
 have hd0:(d:ℂ)≠0:=by exact_mod_cast hd.ne'
 congr 1;push_cast;field_simp
lemma eUnit_ne_one_of_lt (q:ℕ) (a:ℕ) (ha0:0<a) (haq:a<q) : eUnit q (a:ℤ)≠1:=by
 unfold eUnit
 intro h;rw [Complex.exp_eq_one_iff] at h
 obtain ⟨k,hk⟩:=h
 have hq0:0<q:=by omega
 have hq_pos:(0:ℝ)<(q:ℝ):=by positivity
 have hpi:(2*pi:ℝ)≠0:=by positivity
 have hI:Complex.I≠0:=Complex.I_ne_zero
 have h1:((a:ℂ)/(q:ℂ))*(2*↑pi*Complex.I)=(k:ℂ)*(2*↑pi*Complex.I):=by
   have hmul:2*↑pi*Complex.I*((a:ℤ):ℂ)/(q:ℂ)=((a:ℂ)/(q:ℂ))*(2*↑pi*Complex.I):=by push_cast;ring
   rw [← hmul,hk]
 have h2:(a:ℂ)/(q:ℂ)=(k:ℂ) :=mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast pi_ne_zero)) hI) h1
 have h3:(a:ℂ)=(k:ℂ)*(q:ℂ):=(div_eq_iff (by exact_mod_cast (by omega:q≠0))).mp h2
 have h4:(a:ℤ)=k*(q:ℤ):=by exact_mod_cast h3
 have hk0:0<k:=by nlinarith
 have hk1:1≤k:=by omega
 nlinarith
lemma sum_eUnit_zmod (q:ℕ) [NeZero q] (a:ZMod q) : ∑ u:ZMod q,eUnit q ((u.val:ℤ)*(a.val:ℤ))=if a=0 then (q:ℂ) else 0:=by
 have hq:0<q:=NeZero.pos q
 by_cases ha:a=0
 · subst ha
   simp [eUnit_zero,ZMod.card]
 · rw [if_neg ha]
   have ha_pos:0<a.val:=Nat.pos_of_ne_zero (fun h=>ha ((ZMod.val_eq_zero a).mp h))
   have ha_lt:a.val<q:=ZMod.val_lt a
   have hne1:eUnit q (a.val:ℤ)≠1:=eUnit_ne_one_of_lt q a.val ha_pos ha_lt
   set S:=∑ u:ZMod q,eUnit q ((u.val:ℤ)*(a.val:ℤ))
   have hshift:eUnit q (a.val:ℤ)*S=S:=by
     rw [mul_sum]
     have heq:∑ u:ZMod q,eUnit q (a.val:ℤ)*eUnit q ((u.val:ℤ)*(a.val:ℤ)) =∑ u:ZMod q,eUnit q (((u+1).val:ℤ)*(a.val:ℤ)):=by
       refine sum_congr rfl fun u _=>?_
       rw [← eUnit_add]
       apply eUnit_eq_of_dvd q hq
       have hdvd:(q:ℤ)∣(((u.val+1:ℕ):ℤ)-((u+1).val:ℤ)):=by
         rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];push_cast;simp
       have hmul:(a.val:ℤ)+(u.val:ℤ)*(a.val:ℤ)-((u+1).val:ℤ)*(a.val:ℤ) =(((u.val+1:ℕ):ℤ)-((u+1).val:ℤ))*(a.val:ℤ):=by push_cast;ring
       rw [hmul];exact dvd_mul_of_dvd_left hdvd _
     rw [heq];exact Fintype.sum_equiv (Equiv.addRight (1:ZMod q)) _ _ fun _=>rfl
   have hmul0:(eUnit q (a.val:ℤ)-1)*S=0:=by linear_combination hshift
   exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)
lemma sum_eUnit_block_zero (q:ℕ) (hq:0<q) (u:ℕ) (hu1:1≤u) (hu2:u<q) (a:ℤ) : ∑ x∈Ico a (a+(q:ℤ)),eUnit q ((u:ℤ)*x)=0:=by
 have:NeZero q:=⟨by omega⟩
 have hbij:∑ x∈Ico a (a+(q:ℤ)),eUnit q ((u:ℤ)*x) =eUnit q ((u:ℤ)*a)*∑ k∈range q,eUnit q ((u:ℤ)*(k:ℤ)):=by
   rw [mul_sum]
   have hIco:Ico a (a+(q:ℤ))=(range q).image (fun k:ℕ=>a+(k:ℤ)):=by
     ext x;simp only [mem_Ico,Finset.mem_image,mem_range]
     constructor
     · intro hx;exact ⟨(x-a).toNat,by omega,by omega⟩
     · rintro ⟨k,hk,rfl⟩;omega
   rw [hIco,sum_image (by intro i _ j _ h;dsimp only at h;omega)]
   refine sum_congr rfl fun k _=>?_
   rw [← eUnit_add];congr 1;ring
 rw [hbij]
 have hzero:∑ k∈range q,eUnit q ((u:ℤ)*(k:ℤ))=0:=by
   have h1:∑ k∈range q,eUnit q ((u:ℤ)*(k:ℤ)) =∑ k:ZMod q,eUnit q ((k.val:ℤ)*(((u:ZMod q).val:ℤ))):=by
     have hfin:∑ k:ZMod q,eUnit q ((k.val:ℤ)*((u:ZMod q).val:ℤ)) =∑ k∈range q,eUnit q ((k:ℤ)*(u:ℤ)):=by
       have hval:(u:ZMod q).val=u:=ZMod.val_natCast_of_lt hu2
       rw [hval]
       cases q with
       | zero=>omega
       | succ n =>
         rw [← Fin.sum_univ_eq_sum_range (fun k=>eUnit (n+1) ((k:ℤ)*(u:ℤ))) (n+1)];rfl
     rw [hfin]
     refine sum_congr rfl fun k _=>by congr 1;ring
   rw [h1,sum_eUnit_zmod]
   have hne:(u:ZMod q)≠0:=by
     intro hz
     have:=congrArg ZMod.val hz
     rw [ZMod.val_natCast_of_lt hu2,ZMod.val_zero] at this;omega
   simp [hne]
 rw [hzero,mul_zero]
lemma interval_fourier_reduce (q:ℕ) (hq:0<q) (a b:ℤ) : ∃ b':ℤ,b'-a+1≤(q:ℤ)∧∀ u:ℕ,1≤u→u<q → ∑ x∈Icc a b,eUnit q ((u:ℤ)*x) =∑ x∈Icc a b',eUnit q ((u:ℤ)*x):=by
 by_cases hab:b<a
 · refine ⟨a-1,by omega,fun u _ _=>?_⟩
   have h1:Icc a b=∅:=Icc_eq_empty (by omega)
   have h2:Icc a (a-1)=∅:=Icc_eq_empty (by omega)
   rw [h1,h2]
 · let L:ℕ:=(b-a+1).toNat
   let r:ℕ:=L % q
   let k:ℕ:=L/q
   have hL:L=q*k+r:=(Nat.div_add_mod L q).symm
   have hr:r<q:=Nat.mod_lt L hq
   refine ⟨a+(r:ℤ)-1,by omega,fun u hu1 hu2=>?_⟩
   have hIcc_eq:∀ n:ℕ,∑ x∈Ico a (a+(q:ℤ)*(n:ℤ)+(r:ℤ)),eUnit q ((u:ℤ)*x) =∑ x∈Ico a (a+(r:ℤ)),eUnit q ((u:ℤ)*x):=by
     intro n
     induction n with
     | zero=>simp
     | succ m ih =>
       have hsplit:Ico a (a+(q:ℤ)*((m+1:ℕ):ℤ)+(r:ℤ)) =Ico a (a+(q:ℤ)*(m:ℤ)+(r:ℤ)) ∪
           Ico (a+(q:ℤ)*(m:ℤ)+(r:ℤ)) (a+(q:ℤ)*(m:ℤ)+(r:ℤ)+(q:ℤ)):=by
         have h1:a≤a+(q:ℤ)*(m:ℤ)+(r:ℤ):=by nlinarith
         have h2:a+(q:ℤ)*(m:ℤ)+(r:ℤ)≤a+(q:ℤ)*((m+1:ℕ):ℤ)+(r:ℤ):=by push_cast;nlinarith
         have heq:a+(q:ℤ)*((m+1:ℕ):ℤ)+(r:ℤ) =a+(q:ℤ)*(m:ℤ)+(r:ℤ)+(q:ℤ):=by push_cast;ring
         rw [heq]
         exact (Ico_union_Ico_eq_Ico h1 (by omega)).symm
       have hdisj:Disjoint (Ico a (a+(q:ℤ)*(m:ℤ)+(r:ℤ)))
           (Ico (a+(q:ℤ)*(m:ℤ)+(r:ℤ)) (a+(q:ℤ)*(m:ℤ)+(r:ℤ)+(q:ℤ))) :=
         Ico_disjoint_Ico_consecutive _ _ _
       rw [hsplit,sum_union hdisj,ih,sum_eUnit_block_zero q hq u hu1 hu2,add_zero]
   have hIcc1:Icc a b=Ico a (a+(q:ℤ)*(k:ℤ)+(r:ℤ)):=by ext x;simp only [mem_Icc,mem_Ico];omega
   have hIcc2:Icc a (a+(r:ℤ)-1)=Ico a (a+(r:ℤ)):=by ext x;simp only [mem_Icc,mem_Ico];omega
   rw [hIcc1,hIcc2,hIcc_eq k]
lemma norm_sum_eUnit_neg (q:ℕ) (I:Finset ℤ) (u:ℤ) : ‖∑ x∈I,eUnit q (-u*x)‖=‖∑ x∈I,eUnit q (u*x)‖:=by
 have hconj:∑ x∈I,eUnit q (-u*x)=starRingEnd ℂ (∑ x∈I,eUnit q (u*x)):=by
   rw [map_sum]
   refine sum_congr rfl fun x _=>?_
   rw [star_eUnit];congr 1;ring
 rw [hconj,Complex.norm_conj]
lemma fourier_count_2d (q:ℕ) [NeZero q] (I J:Finset ℤ) (P:ZMod q→ZMod q→Prop) [DecidableRel P] : (((I ×ˢ J).filter (fun xy=>P (xy.1:ZMod q) (xy.2:ZMod q))).card:ℂ) =(1/((q:ℂ)^2))*∑ u:ZMod q,∑ v:ZMod q,(∑ x∈I,eUnit q (-(u.val:ℤ)*x)) *(∑ y∈J,eUnit q (-(v.val:ℤ)*y)) *(∑ x':ZMod q,∑ y':ZMod q,
         if P x' y' then eUnit q ((u.val:ℤ)*(x'.val:ℤ)+(v.val:ℤ)*(y'.val:ℤ)) else 0):=by
 have hq:0<q:=NeZero.pos q
 have hq0:(q:ℂ)≠0:=by exact_mod_cast hq.ne'
 have hrhs:∑ u:ZMod q,∑ v:ZMod q,(∑ x∈I,eUnit q (-(u.val:ℤ)*x)) *(∑ y∈J,eUnit q (-(v.val:ℤ)*y)) *(∑ x':ZMod q,∑ y':ZMod q,
       if P x' y' then eUnit q ((u.val:ℤ)*(x'.val:ℤ)+(v.val:ℤ)*(y'.val:ℤ)) else 0) =
     ∑ x∈I,∑ y∈J,∑ x':ZMod q,∑ y':ZMod q,
       if P x' y' then
         (∑ u:ZMod q,eUnit q ((u.val:ℤ)*((x'.val:ℤ)-x))) *
         (∑ v:ZMod q,eUnit q ((v.val:ℤ)*((y'.val:ℤ)-y)))
       else 0:=by
   have hstep1:∀ u v:ZMod q,(∑ x∈I,eUnit q (-(u.val:ℤ)*x)) *(∑ y∈J,eUnit q (-(v.val:ℤ)*y)) *(∑ x':ZMod q,∑ y':ZMod q,
         if P x' y' then eUnit q ((u.val:ℤ)*(x'.val:ℤ)+(v.val:ℤ)*(y'.val:ℤ)) else 0) =
       ∑ x∈I,∑ y∈J,∑ x':ZMod q,∑ y':ZMod q,
         if P x' y' then
           eUnit q ((u.val:ℤ)*((x'.val:ℤ)-x))*eUnit q ((v.val:ℤ)*((y'.val:ℤ)-y))
         else 0:=by
     intro u v;rw [sum_mul,sum_mul]
     refine sum_congr rfl fun x _=>?_
     rw [show (eUnit q (-(u.val:ℤ)*x)*∑ y∈J,eUnit q (-(v.val:ℤ)*y)) =∑ y∈J,eUnit q (-(u.val:ℤ)*x)*eUnit q (-(v.val:ℤ)*y) by rw [mul_sum]]
     rw [sum_mul]
     refine sum_congr rfl fun y _=>?_
     rw [mul_sum]
     refine sum_congr rfl fun x' _=>?_
     rw [mul_sum]
     refine sum_congr rfl fun y' _=>?_
     split_ifs
     · rw [eUnit_add]
       have h1:-(u.val:ℤ)*x+(u.val:ℤ)*(x'.val:ℤ)=(u.val:ℤ)*((x'.val:ℤ)-x):=by ring
       have h2:-(v.val:ℤ)*y+(v.val:ℤ)*(y'.val:ℤ)=(v.val:ℤ)*((y'.val:ℤ)-y):=by ring
       rw [← h1,← h2,eUnit_add,eUnit_add];ring
     · simp
   simp_rw [hstep1]
   have hswap:∀ (f:ZMod q→ZMod q→ℤ→ℤ→ZMod q→ZMod q→ℂ),∑ u:ZMod q,∑ v:ZMod q,∑ x∈I,∑ y∈J,∑ x':ZMod q,∑ y':ZMod q,f u v x y x' y' =∑ x∈I,∑ y∈J,∑ x':ZMod q,∑ y':ZMod q,∑ u:ZMod q,∑ v:ZMod q,f u v x y x' y':=by
     intro f
     calc ∑ u,∑ v,∑ x∈I,∑ y∈J,∑ x',∑ y',f u v x y x' y'
         = ∑ u,∑ x∈I,∑ v,∑ y∈J,∑ x',∑ y',f u v x y x' y':=by
             refine sum_congr rfl fun u _=>sum_comm
       _=∑ x∈I,∑ u,∑ v,∑ y∈J,∑ x',∑ y',f u v x y x' y':=sum_comm
       _=∑ x∈I,∑ u,∑ y∈J,∑ v,∑ x',∑ y',f u v x y x' y':=by
             refine sum_congr rfl fun x _=>sum_congr rfl fun u _=>sum_comm
       _=∑ x∈I,∑ y∈J,∑ u,∑ v,∑ x',∑ y',f u v x y x' y':=by
             refine sum_congr rfl fun x _=>sum_comm
       _=∑ x∈I,∑ y∈J,∑ u,∑ x',∑ v,∑ y',f u v x y x' y':=by
             refine sum_congr rfl fun x _=>sum_congr rfl fun y _ =>
               sum_congr rfl fun u _=>sum_comm
       _=∑ x∈I,∑ y∈J,∑ x',∑ u,∑ v,∑ y',f u v x y x' y':=by
             refine sum_congr rfl fun x _=>sum_congr rfl fun y _=>sum_comm
       _=∑ x∈I,∑ y∈J,∑ x',∑ u,∑ y',∑ v,f u v x y x' y':=by
             refine sum_congr rfl fun x _=>sum_congr rfl fun y _ =>
               sum_congr rfl fun x' _=>sum_congr rfl fun u _=>sum_comm
       _=∑ x∈I,∑ y∈J,∑ x',∑ y',∑ u,∑ v,f u v x y x' y':=by
             refine sum_congr rfl fun x _=>sum_congr rfl fun y _ =>
               sum_congr rfl fun x' _=>sum_comm
   rw [hswap]
   refine sum_congr rfl fun x _=>sum_congr rfl fun y _ =>
     sum_congr rfl fun x' _=>sum_congr rfl fun y' _=>?_
   split_ifs
   · rw [sum_mul]
     refine sum_congr rfl fun u _=>(mul_sum _ _ _).symm
   · simp
 rw [hrhs]
 have horth:∀ (z:ℤ) (z':ZMod q),∑ u:ZMod q,eUnit q ((u.val:ℤ)*((z'.val:ℤ)-z)) =
     if z'=(z:ZMod q) then (q:ℂ) else 0:=by
   intro z z'
   have heq:∑ u:ZMod q,eUnit q ((u.val:ℤ)*((z'.val:ℤ)-z)) =∑ u:ZMod q,eUnit q ((u.val:ℤ)*((z'-(z:ZMod q)).val:ℤ)):=by
     refine sum_congr rfl fun u _=>eUnit_eq_of_dvd q hq _ _ ?_
     have hdvd:(q:ℤ)∣(((z'.val:ℤ)-z)-((z'-(z:ZMod q)).val:ℤ)):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp
     have hfac:(u.val:ℤ)*((z'.val:ℤ)-z)-(u.val:ℤ)*((z'-(z:ZMod q)).val:ℤ) =(u.val:ℤ)*(((z'.val:ℤ)-z)-((z'-(z:ZMod q)).val:ℤ)):=by ring
     rw [hfac];exact dvd_mul_of_dvd_right hdvd _
   rw [heq,sum_eUnit_zmod];simp [sub_eq_zero]
 simp_rw [horth]
 have hinner:∀ x∈I,∀ y∈J,(∑ x':ZMod q,∑ y':ZMod q,
       if P x' y' then (if x'=(x:ZMod q) then (q:ℂ) else 0)*(if y'=(y:ZMod q) then (q:ℂ) else 0)
       else 0)=if P (x:ZMod q) (y:ZMod q) then (q:ℂ)^2 else 0:=by
   intro x _ y _
   have h1:∀ x':ZMod q,(∑ y':ZMod q,
         if P x' y' then (if x'=(x:ZMod q) then (q:ℂ) else 0)*(if y'=(y:ZMod q) then (q:ℂ) else 0)
         else 0) =
       if x'=(x:ZMod q) then (if P x' (y:ZMod q) then (q:ℂ)^2 else 0) else 0:=by
     intro x';rw [sum_eq_single (y:ZMod q)]
     · by_cases hx:x'=(x:ZMod q) <;> by_cases hp:P x' (y:ZMod q) <;> simp [hx,hp,sq]
     · intro y' _ hne;simp [hne]
     · intro h;exact absurd (mem_univ _) h
   simp_rw [h1];rw [sum_eq_single (x:ZMod q)]
   · simp
   · intro x' _ hne;simp [hne]
   · intro h;exact absurd (mem_univ _) h
 have hsum_eval:(∑ x∈I,∑ y∈J,∑ x':ZMod q,∑ y':ZMod q,
     if P x' y' then
       (if x'=(x:ZMod q) then (q:ℂ) else 0)*(if y'=(y:ZMod q) then (q:ℂ) else 0)
     else 0) =
     (((I ×ˢ J).filter (fun xy=>P (xy.1:ZMod q) (xy.2:ZMod q))).card:ℂ)*(q:ℂ)^2:=by
   have h2:(∑ x∈I,∑ y∈J,if P (x:ZMod q) (y:ZMod q) then (q:ℂ)^2 else 0) =(((I ×ˢ J).filter (fun xy=>P (xy.1:ZMod q) (xy.2:ZMod q))).card:ℂ)*(q:ℂ)^2:=by rw [← sum_product',← sum_filter,sum_const,nsmul_eq_mul]
   rw [← h2]
   refine sum_congr rfl fun x hx=>sum_congr rfl fun y hy=>hinner x hx y hy
 rw [hsum_eval];field_simp
lemma totient_mul_of_dvd (q D1:ℕ) (hq:0<q) (hD1q:D1∣q) : totient (q*D1)=D1*totient q:=by
 have hD1_pos:0<D1:=Nat.pos_of_dvd_of_pos hD1q hq
 have hpf:(q*D1).primeFactors=q.primeFactors:=by
   rw [Nat.primeFactors_mul hq.ne' hD1_pos.ne'];exact union_eq_left.mpr (Nat.primeFactors_mono hD1q hq.ne')
 have h1:(totient (q*D1):ℚ)=(q*D1:ℚ)*∏ p∈(q*D1).primeFactors,(1-(p:ℚ)⁻¹):=by simpa [Nat.cast_mul] using Nat.totient_eq_mul_prod_factors (q*D1)
 have h2:(totient q:ℚ)=(q:ℚ)*∏ p∈q.primeFactors,(1-(p:ℚ)⁻¹) :=Nat.totient_eq_mul_prod_factors q
 have h3:(totient (q*D1):ℚ)=(D1:ℚ)*(totient q:ℚ):=by rw [h1,hpf,h2];ring
 exact_mod_cast h3
lemma unitsMap_surjective_of_dvd_self (q D1:ℕ) (hq:0<q) (hD1q:D1∣q) : Function.Surjective (ZMod.unitsMap (dvd_mul_left D1 q)):=by
 have hD1_pos:0<D1:=Nat.pos_of_dvd_of_pos hD1q hq
 have:NeZero (q*D1):=⟨Nat.mul_ne_zero hq.ne' hD1_pos.ne'⟩
 have:NeZero D1:=⟨hD1_pos.ne'⟩
 intro u
 let x:ℕ:=(u:ZMod D1).val
 have hx_cop:Nat.Coprime x D1:=by
   have hunit:IsUnit (x:ZMod D1):=by rw [ZMod.natCast_zmod_val];exact u.isUnit
   exact (ZMod.isUnit_iff_coprime x D1).mp hunit
 let q2:ℕ:=∏ r∈q.primeFactors.filter (fun r=>¬ r∣D1),r
 have hq2_cop:Nat.Coprime D1 q2:=by
   refine Nat.coprime_prod_right_iff.mpr fun r hr=>?_
   have hr':=mem_filter.mp hr
   have hrp:r.Prime:=Nat.prime_of_mem_primeFactors hr'.1
   exact (hrp.coprime_iff_not_dvd.mpr hr'.2).symm
 let cr:=Nat.chineseRemainder hq2_cop x 1
 let y:ℕ:=cr.val
 have hy1:y ≡ x [MOD D1]:=cr.property.1
 have hy2:y ≡ 1 [MOD q2]:=cr.property.2
 have hy_cop:Nat.Coprime y (q*D1):=by
   rw [Nat.coprime_iff_gcd_eq_one]
   by_contra hne
   let r:=(Nat.gcd y (q*D1)).minFac
   have hr:r.Prime:=Nat.minFac_prime hne
   have hry:r∣y:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_left y (q*D1))
   have hrM:r∣q*D1:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right y (q*D1))
   have hrq:r∣q:=by
     rcases hr.dvd_mul.mp hrM with h | h
     · exact h
     · exact h.trans hD1q
   by_cases hrD1:r∣D1
   · have hrx:r∣x:=(Nat.ModEq.dvd_iff (hy1.of_dvd hrD1) dvd_rfl).mp hry
     have hg:r∣Nat.gcd x D1:=Nat.dvd_gcd hrx hrD1
     rw [hx_cop.gcd_eq_one] at hg;exact hr.ne_one (Nat.eq_one_of_dvd_one hg)
   · have hrq2:r∣q2:=dvd_prod_of_mem _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hrq,hq.ne'⟩,hrD1⟩)
     have hr1:r∣1:=(Nat.ModEq.dvd_iff (hy2.of_dvd hrq2) dvd_rfl).mp hry
     exact hr.ne_one (Nat.eq_one_of_dvd_one hr1)
 refine ⟨ZMod.unitOfCoprime y hy_cop,?_⟩
 apply Units.ext
 change ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (y:ZMod (q*D1))=(u:ZMod D1)
 rw [map_natCast]
 have heq:(y:ZMod D1)=(x:ZMod D1):=(ZMod.natCast_eq_natCast_iff y x D1).mpr hy1
 rw [heq,ZMod.natCast_zmod_val]
lemma card_units_fiber_zmod (q D1:ℕ) [NeZero q] [NeZero D1] (hD1q:D1∣q) (a0:(ZMod D1)ˣ) : ((univ.filter (fun a:(ZMod (q*D1))ˣ=>ZMod.unitsMap (dvd_mul_left D1 q) a=a0)).card:ℝ) =(totient q:ℝ)*((D1:ℝ)/(totient D1:ℝ)):=by
 classical
 have hq:0<q:=NeZero.pos q
 have hD1_pos:0<D1:=NeZero.pos D1
 let f:=ZMod.unitsMap (dvd_mul_left D1 q)
 have hsurj:Function.Surjective f:=unitsMap_surjective_of_dvd_self q D1 hq hD1q
 have hfib_eq:∀ u v:(ZMod D1)ˣ,(univ.filter (fun a:(ZMod (q*D1))ˣ=>f a=u)).card =(univ.filter (fun a:(ZMod (q*D1))ˣ=>f a=v)).card:=by
   intro u v
   obtain ⟨g,hg⟩:=hsurj (v*u⁻¹)
   refine card_bij (fun a _=>g*a) ?_ ?_ ?_
   · intro a ha
     simp only [mem_filter,mem_univ,true_and] at ha ⊢;rw [map_mul,hg,ha];group
   · intro a1 _ a2 _ h;exact mul_left_cancel h
   · intro b hb
     simp only [mem_filter,mem_univ,true_and] at hb
     refine ⟨g⁻¹*b,?_,by group⟩
     simp only [mem_filter,mem_univ,true_and];rw [map_mul,map_inv,hg,hb];group
 have hsum:(univ:Finset (ZMod (q*D1))ˣ).card =∑ u:(ZMod D1)ˣ,(univ.filter (fun a:(ZMod (q*D1))ˣ=>f a=u)).card:=by rw [← card_eq_sum_card_fiberwise (f:=f) (t:=univ) (fun _ _=>mem_univ _)]
 have hmul_card:totient (q*D1) =totient D1*(univ.filter (fun a:(ZMod (q*D1))ˣ=>f a=a0)).card:=by
   have h1:(univ:Finset (ZMod (q*D1))ˣ).card=totient (q*D1):=by rw [card_univ,ZMod.card_units_eq_totient]
   have h2:(univ:Finset (ZMod D1)ˣ).card=totient D1:=by rw [card_univ,ZMod.card_units_eq_totient]
   rw [← h1,hsum]
   have hconst:∑ u:(ZMod D1)ˣ,(univ.filter (fun a:(ZMod (q*D1))ˣ=>f a=u)).card =∑ _u:(ZMod D1)ˣ,(univ.filter (fun a:(ZMod (q*D1))ˣ=>f a=a0)).card :=sum_congr rfl fun u _=>hfib_eq u a0
   rw [hconst,sum_const,smul_eq_mul,h2]
 have htot_mul:totient (q*D1)=D1*totient q:=totient_mul_of_dvd q D1 hq hD1q
 have hnat:totient D1*(univ.filter (fun a:(ZMod (q*D1))ˣ=>f a=a0)).card =D1*totient q:=by linarith
 have hpos:(0:ℝ)<(totient D1:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hD1_pos
 have hreal:(totient D1:ℝ)*((univ.filter (fun a:(ZMod (q*D1))ˣ=>f a=a0)).card:ℝ) =(D1:ℝ)*(totient q:ℝ):=by exact_mod_cast hnat
 have hne:(totient D1:ℝ)≠0:=hpos.ne'
 rw [mul_div_assoc',eq_div_iff hne]
 change ((univ.filter (fun a:(ZMod (q*D1))ˣ=>f a=a0)).card:ℝ)*(totient D1:ℝ) =(totient q:ℝ)*(D1:ℝ)
 linarith
noncomputable def SliceC (R D:ℕ) (g0:ZMod D × ZMod D × ZMod D × ZMod D) (c:ℤ):Finset (ℤ × ℤ) :=((Icc (-(R:ℤ)) R) ×ˢ (Icc (-(R:ℤ)) R)).filter fun ad =>
   c∣(ad.1*ad.2-1) ∧
   (ad.1:ZMod D)=g0.1 ∧
   ((ad.1*ad.2-1)/c:ZMod D)=g0.2.1 ∧
   (ad.2:ZMod D)=g0.2.2.2
lemma card_Icc_cong_approx (R D:ℕ) (hD:1≤D) (a0:ℤ) :
   let xMin:ℤ:=(-(R:ℤ)-a0+(D:ℤ)-1)/(D:ℤ)
   let xMax:ℤ:=((R:ℤ)-a0)/(D:ℤ)
   (∀ x:ℤ,(-(R:ℤ)≤a0+(D:ℤ)*x∧a0+(D:ℤ)*x≤R)↔x∈Icc xMin xMax) ∧
   |(((Icc xMin xMax).card:ℝ)-2*(R:ℝ)/(D:ℝ))|≤2:=by
 intro xMin xMax
 have hDpos:(0:ℤ)<(D:ℤ):=by omega
 have hiff:∀ x:ℤ,(-(R:ℤ)≤a0+(D:ℤ)*x∧a0+(D:ℤ)*x≤R)↔x∈Icc xMin xMax:=by
   intro x;rw [mem_Icc]
   constructor
   · rintro ⟨h1,h2⟩
     constructor
     · dsimp only [xMin]
       rw [Int.ediv_le_iff_le_mul hDpos,mul_comm];omega
     · dsimp only [xMax]
       rw [Int.le_ediv_iff_mul_le hDpos,mul_comm];omega
   · rintro ⟨h1,h2⟩
     dsimp only [xMin] at h1;dsimp only [xMax] at h2;rw [Int.ediv_le_iff_le_mul hDpos,mul_comm] at h1;rw [Int.le_ediv_iff_mul_le hDpos,mul_comm] at h2;omega
 refine ⟨hiff,?_⟩
 have hDposR:(0:ℝ)<(D:ℝ):=by positivity
 have hmax1:(D:ℤ)*xMax≤(R:ℤ)-a0:=by dsimp only [xMax];rw [mul_comm];exact Int.ediv_mul_le _ hDpos.ne'
 have hmax2:(R:ℤ)-a0<(D:ℤ)*(xMax+1):=by
   dsimp only [xMax]
   have hrem:=Int.emod_lt_of_pos ((R:ℤ)-a0) hDpos
   have hdiv:=Int.mul_ediv_add_emod ((R:ℤ)-a0) (D:ℤ)
   nlinarith
 have hmin1:(D:ℤ)*xMin≤-(R:ℤ)-a0+(D:ℤ)-1:=by dsimp only [xMin];rw [mul_comm];exact Int.ediv_mul_le _ hDpos.ne'
 have hmin2:-(R:ℤ)-a0+(D:ℤ)-1<(D:ℤ)*(xMin+1):=by
   dsimp only [xMin]
   have hrem:=Int.emod_lt_of_pos (-(R:ℤ)-a0+(D:ℤ)-1) hDpos
   have hdiv:=Int.mul_ediv_add_emod (-(R:ℤ)-a0+(D:ℤ)-1) (D:ℤ)
   nlinarith
 have hdiff_le:(D:ℤ)*(xMax+1-xMin)≤2*(R:ℤ)+2*(D:ℤ):=by nlinarith
 have hdiff_ge:2*(R:ℤ)-2*(D:ℤ)≤(D:ℤ)*(xMax+1-xMin):=by nlinarith
 by_cases hle:xMin≤xMax+1
 · have hcard:((Icc xMin xMax).card:ℝ)=((xMax+1-xMin:ℤ):ℝ):=by
     rw [Int.card_Icc]
     have hnn:0≤xMax+1-xMin:=by omega
     exact_mod_cast Int.toNat_of_nonneg hnn
   rw [hcard,abs_le]
   have hleR:(D:ℝ)*((xMax+1-xMin:ℤ):ℝ)≤2*(R:ℝ)+2*(D:ℝ):=by exact_mod_cast hdiff_le
   have hgeR:2*(R:ℝ)-2*(D:ℝ)≤(D:ℝ)*((xMax+1-xMin:ℤ):ℝ):=by exact_mod_cast hdiff_ge
   constructor
   · have h1:(D:ℝ)*(-2+2*(R:ℝ)/(D:ℝ))=2*(R:ℝ)-2*(D:ℝ):=by field_simp;ring
     have h2:(D:ℝ)*(-2+2*(R:ℝ)/(D:ℝ))≤(D:ℝ)*((xMax+1-xMin:ℤ):ℝ):=by linarith
     have h3:=le_of_mul_le_mul_left h2 hDposR
     linarith
   · have h1:(D:ℝ)*(2+2*(R:ℝ)/(D:ℝ))=2*(R:ℝ)+2*(D:ℝ):=by field_simp;ring
     have h2:(D:ℝ)*((xMax+1-xMin:ℤ):ℝ)≤(D:ℝ)*(2+2*(R:ℝ)/(D:ℝ)):=by linarith
     have h3:=le_of_mul_le_mul_left h2 hDposR
     linarith
 · have hemp:Icc xMin xMax=∅:=Icc_eq_empty (by omega)
   rw [hemp,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
   have:2*(R:ℤ)≤2*(D:ℤ):=by nlinarith
   have hRle:2*(R:ℝ)≤2*(D:ℝ):=by exact_mod_cast this
   rw [div_le_iff₀ hDposR];linarith
private lemma fixed_c_char_sum_bounds (h_ram:∀ (q:ℕ) [NeZero q] (u:ℤ),‖ramanujan q u‖≤(Int.gcd u q:ℝ)) (C_K:ℝ) (hCK_pos:0<C_K) (h_kloo:∀ (q:ℕ) [NeZero q] (u v:ℤ),‖kloosterman q u v‖≤C_K*((Nat.gcd (Int.gcd u q) (Int.gcd v q):ℝ)^((1:ℝ)/4))*(q:ℝ)^((7:ℝ)/8)) (D:ℕ) (hD:Squarefree D) (g0:ZMod D × ZMod D × ZMod D × ZMod D) (hg0:g0.1*g0.2.2.2-g0.2.1*g0.2.2.1=1) (c:ℤ) (_hc_ne:c≠0) (hc_mod:(c:ZMod D)=g0.2.2.1) (q D1 D2 M':ℕ) [NeZero q] [NeZero D1] [NeZero M'] (hq_eq:q=c.natAbs) (hD1_eq:D1=Nat.gcd q D) (hD1D:D1∣D) (hD1q:D1∣q) (hD_split:D1*D2=D) (hcop_D2q:Nat.Coprime D2 q) (hcop_D2M':Nat.Coprime D2 M') (hM'_eq:M'=q*D1) (hm_cop:Nat.Coprime (1+(g0.2.1.val:ℤ)*c).natAbs M') (hm_unit:IsUnit ((1+(g0.2.1.val:ℤ)*c:ℤ):ZMod M')) :
   let a0:ℤ:=g0.1.val
   let b0:ℤ:=g0.2.1.val
   let d0:ℤ:=g0.2.2.2.val
   let m:ℤ:=1+b0*c
   let aOf:ZMod q→ZMod M':=fun x'=>((a0+(D:ℤ)*(x'.val:ℤ):ℤ):ZMod M')
   let dOf:ZMod q→ZMod M':=fun y'=>((d0+(D:ℤ)*(y'.val:ℤ):ℤ):ZMod M')
   let P:ZMod q→ZMod q→Prop:=fun x' y'=>aOf x'*dOf y'=(m:ZMod M')
   let T:ZMod q→ZMod q→ℂ:=fun u v =>
     ∑ x':ZMod q,∑ y':ZMod q,
       if P x' y' then eUnit q ((u.val:ℤ)*(x'.val:ℤ)+(v.val:ℤ)*(y'.val:ℤ)) else 0
   T 0 0=(((totient q:ℝ)*((D1:ℝ)/(totient D1:ℝ)):ℝ):ℂ) ∧
   (∀ u:ZMod q,‖T u 0‖≤(D1:ℝ)*(Nat.gcd u.val q:ℝ)) ∧
   (∀ v:ZMod q,‖T 0 v‖≤(D1:ℝ)*(Nat.gcd v.val q:ℝ)) ∧
   (∀ u v:ZMod q,‖T u v‖≤C_K*(D1:ℝ)^((9:ℝ)/8)*(Nat.gcd v.val q:ℝ)^((1:ℝ)/4)*(q:ℝ)^((7:ℝ)/8)):=by
 classical
 subst hM'_eq
 intro a0 b0 d0 m aOf dOf P T
 have:NeZero D:=⟨hD.ne_zero⟩
 have hq_pos:0<q:=NeZero.pos q
 have hD1_pos:0<D1:=NeZero.pos D1
 have hM'_pos:0<q*D1:=Nat.mul_pos hq_pos hD1_pos
 have haOf_int:∀ x:ℤ,aOf (x:ZMod q)=((a0+(D:ℤ)*x:ℤ):ZMod (q*D1)):=by
   intro x;dsimp only [aOf];rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
   have hq_dvd:(q:ℤ)∣(((x:ZMod q).val:ℤ)-x):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp
   have hfac:(a0+(D:ℤ)*((x:ZMod q).val:ℤ))-(a0+(D:ℤ)*x) =(D:ℤ)*(((x:ZMod q).val:ℤ)-x):=by ring
   rw [hfac,← hD_split]
   obtain ⟨t,ht⟩:=hq_dvd
   refine ⟨(D2:ℤ)*t,?_⟩
   push_cast;rw [ht];ring
 have hdOf_int:∀ y:ℤ,dOf (y:ZMod q)=((d0+(D:ℤ)*y:ℤ):ZMod (q*D1)):=by
   intro y;dsimp only [dOf];rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
   have hq_dvd:(q:ℤ)∣(((y:ZMod q).val:ℤ)-y):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp
   have hfac:(d0+(D:ℤ)*((y:ZMod q).val:ℤ))-(d0+(D:ℤ)*y) =(D:ℤ)*(((y:ZMod q).val:ℤ)-y):=by ring
   rw [hfac,← hD_split]
   obtain ⟨t,ht⟩:=hq_dvd
   refine ⟨(D2:ℤ)*t,?_⟩
   push_cast;rw [ht];ring
 have hc0_D1:ZMod.castHom hD1D (ZMod D1) g0.2.2.1=0:=by
   have h1:(D1:ℤ)∣(g0.2.2.1.val:ℤ):=by
     have hD_c:(D:ℤ)∣(c-(g0.2.2.1.val:ℤ)):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hc_mod,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
     have hD1_sub:(D1:ℤ)∣(c-(g0.2.2.1.val:ℤ)) :=(by exact_mod_cast hD1D:(D1:ℤ)∣D).trans hD_c
     have hD1_c:(D1:ℤ)∣c:=Int.natCast_dvd.mpr (hq_eq ▸ hD1q)
     have:=dvd_sub hD1_c hD1_sub
     simpa using this
   have h2:((g0.2.2.1.val:ℤ):ZMod D1)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ D1).mpr h1
   have h3:ZMod.castHom hD1D (ZMod D1) g0.2.2.1=((g0.2.2.1.val:ℤ):ZMod D1):=by
     have hv:((g0.2.2.1.val:ℕ):ZMod D)=g0.2.2.1:=ZMod.natCast_zmod_val g0.2.2.1
     conv_lhs=>rw [← hv]
     rw [map_natCast,Int.cast_natCast]
   rw [h3,h2]
 have ha0d0_D1:ZMod.castHom hD1D (ZMod D1) g0.1*ZMod.castHom hD1D (ZMod D1) g0.2.2.2=1:=by
   have hmul:=congrArg (ZMod.castHom hD1D (ZMod D1)) hg0
   simp only [map_sub,map_mul,map_one,hc0_D1,mul_zero,sub_zero] at hmul;exact hmul
 have ha0_unit_D1:IsUnit (ZMod.castHom hD1D (ZMod D1) g0.1) :=⟨⟨_,_,ha0d0_D1,by rw [mul_comm];exact ha0d0_D1⟩,rfl⟩
 let a0U:(ZMod D1)ˣ:=ha0_unit_D1.unit
 let d0U:(ZMod D1)ˣ:=a0U⁻¹
 have hd0U_val:(d0U:ZMod D1)=ZMod.castHom hD1D (ZMod D1) g0.2.2.2:=by
   apply a0U.isUnit.mul_left_cancel
   have ha0_eq:(a0U:ZMod D1)=ZMod.castHom hD1D (ZMod D1) g0.1:=rfl
   have hmul1:(a0U:ZMod D1)*(d0U:ZMod D1)=1:=Units.mul_inv a0U
   rw [hmul1,ha0_eq,ha0d0_D1]
 let mU:(ZMod (q*D1))ˣ:=hm_unit.unit
 have hmU_D1:ZMod.unitsMap (dvd_mul_left D1 q) mU=1:=by
   apply Units.ext
   change ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (m:ZMod (q*D1))=1
   rw [map_intCast]
   have hcD1:(D1:ℤ)∣c:=Int.natCast_dvd.mpr (hq_eq ▸ hD1q)
   have h0:(c:ZMod D1)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd c D1).mpr hcD1
   simp [m,h0]
 obtain ⟨D2_inv,kD2,hD2_inv⟩:∃ D2_inv kD2:ℤ,(D2:ℤ)*D2_inv+((q*D1:ℕ):ℤ)*kD2=1:=by
   have hcopZ:IsCoprime (D2:ℤ) ((q*D1:ℕ):ℤ) :=Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast];exact hcop_D2M')
   obtain ⟨u,v,huv⟩:=hcopZ
   exact ⟨u,v,by linarith⟩
 have hD2inv_cop:Nat.Coprime D2_inv.natAbs (q*D1):=by
   have hcopZ:IsCoprime D2_inv ((q*D1:ℕ):ℤ):=⟨(D2:ℤ),kD2,by linarith⟩
   exact Int.isCoprime_iff_gcd_eq_one.mp hcopZ
 let Fib:Finset (ZMod (q*D1))ˣ :=univ.filter (fun a:(ZMod (q*D1))ˣ=>ZMod.unitsMap (dvd_mul_left D1 q) a=a0U)
 have hT_eq_fib:∀ u v:ZMod q,T u v=eUnit (q*D1) (-(u.val:ℤ)*D2_inv*a0-(v.val:ℤ)*D2_inv*d0) *∑ a∈Fib,eUnit (q*D1) ((u.val:ℤ)*D2_inv*((a:ZMod (q*D1)).val:ℤ) +(v.val:ℤ)*D2_inv*m*(((a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)):=by
   intro u v
   let Pairs:=(univ:Finset (ZMod q × ZMod q)).filter (fun xy=>P xy.1 xy.2)
   have hT_pairs:T u v=∑ xy∈Pairs,eUnit q ((u.val:ℤ)*(xy.1.val:ℤ)+(v.val:ℤ)*(xy.2.val:ℤ)):=by
     dsimp only [T,Pairs];rw [← sum_product',← sum_filter];rfl
   rw [hT_pairs,mul_sum]
   refine sum_bij (fun xy hxy=>by
       have hP:aOf xy.1*dOf xy.2=(m:ZMod (q*D1)):=(mem_filter.mp hxy).2
       have hu:IsUnit (aOf xy.1):=isUnit_of_mul_isUnit_left (hP ▸ hm_unit)
       exact hu.unit) ?_ ?_ ?_ ?_
   · intro xy hxy
     simp only [Fib,mem_filter,mem_univ,true_and]
     apply Units.ext
     change ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (aOf xy.1)=ZMod.castHom hD1D (ZMod D1) g0.1
     dsimp only [aOf];rw [map_intCast]
     have hDD1:(D1:ℤ)∣(D:ℤ):=by exact_mod_cast hD1D
     have hD0:((D:ℤ):ZMod D1)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd (D:ℤ) D1).mpr hDD1
     simp only [Int.cast_add,Int.cast_mul,hD0,zero_mul,add_zero,a0,Int.cast_natCast]
     have hv:((g0.1.val:ℕ):ZMod D)=g0.1:=ZMod.natCast_zmod_val g0.1
     conv_rhs=>rw [← hv]
     rw [map_natCast]
   · intro xy1 hxy1 xy2 hxy2 heq
     have hP1:aOf xy1.1*dOf xy1.2=(m:ZMod (q*D1)):=(mem_filter.mp hxy1).2
     have hP2:aOf xy2.1*dOf xy2.2=(m:ZMod (q*D1)):=(mem_filter.mp hxy2).2
     have ha_eq:aOf xy1.1=aOf xy2.1:=congrArg Units.val heq
     have hx_eq:xy1.1=xy2.1:=by
       have hdvd:((q*D1:ℕ):ℤ)∣((D:ℤ)*((xy1.1.val:ℤ)-(xy2.1.val:ℤ))):=by
         have h1:((q*D1:ℕ):ℤ)∣((a0+(D:ℤ)*(xy1.1.val:ℤ))-(a0+(D:ℤ)*(xy2.1.val:ℤ))):=by
           rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub];exact sub_eq_zero.mpr ha_eq
         convert h1 using 1;ring
       have hq_dvd:(q:ℤ)∣((D2:ℤ)*((xy1.1.val:ℤ)-(xy2.1.val:ℤ))):=by
         have hmul:(D1:ℤ)*(q:ℤ)∣(D1:ℤ)*((D2:ℤ)*((xy1.1.val:ℤ)-(xy2.1.val:ℤ))):=by
           rw [← hD_split] at hdvd;push_cast at hdvd ⊢
           convert hdvd using 1 <;> ring
         exact (mul_dvd_mul_iff_left (by omega:(D1:ℤ)≠0)).mp hmul
       have hcopZ:IsCoprime (q:ℤ) (D2:ℤ):=Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop_D2q.symm)
       have hq_sub:(q:ℤ)∣((xy1.1.val:ℤ)-(xy2.1.val:ℤ)):=hcopZ.dvd_of_dvd_mul_left hq_dvd
       have hz:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_sub
       simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero] at hz;exact hz
     have hu1:IsUnit (aOf xy1.1):=isUnit_of_mul_isUnit_left (hP1 ▸ hm_unit)
     have hd_eq:dOf xy1.2=dOf xy2.2:=hu1.mul_left_cancel (by rw [hP1,ha_eq];exact hP2.symm)
     have hy_eq:xy1.2=xy2.2:=by
       have hdvd:((q*D1:ℕ):ℤ)∣((D:ℤ)*((xy1.2.val:ℤ)-(xy2.2.val:ℤ))):=by
         have h1:((q*D1:ℕ):ℤ)∣((d0+(D:ℤ)*(xy1.2.val:ℤ))-(d0+(D:ℤ)*(xy2.2.val:ℤ))):=by
           rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub];exact sub_eq_zero.mpr hd_eq
         convert h1 using 1;ring
       have hq_dvd:(q:ℤ)∣((D2:ℤ)*((xy1.2.val:ℤ)-(xy2.2.val:ℤ))):=by
         have hmul:(D1:ℤ)*(q:ℤ)∣(D1:ℤ)*((D2:ℤ)*((xy1.2.val:ℤ)-(xy2.2.val:ℤ))):=by
           rw [← hD_split] at hdvd;push_cast at hdvd ⊢
           convert hdvd using 1 <;> ring
         exact (mul_dvd_mul_iff_left (by omega:(D1:ℤ)≠0)).mp hmul
       have hcopZ:IsCoprime (q:ℤ) (D2:ℤ):=Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop_D2q.symm)
       have hq_sub:(q:ℤ)∣((xy1.2.val:ℤ)-(xy2.2.val:ℤ)):=hcopZ.dvd_of_dvd_mul_left hq_dvd
       have hz:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_sub
       simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero] at hz;exact hz
     exact Prod.ext hx_eq hy_eq
   · intro a ha
     simp only [Fib,mem_filter,mem_univ,true_and] at ha
     have ha_diff:(D1:ℤ)∣(((a:ZMod (q*D1)).val:ℤ)-a0):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast]
       have h1:(((a:ZMod (q*D1)).val:ℕ):ZMod D1) =ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (a:ZMod (q*D1)):=by
         have hv:(((a:ZMod (q*D1)).val:ℕ):ZMod (q*D1))=(a:ZMod (q*D1)):=ZMod.natCast_zmod_val _
         conv_rhs=>rw [← hv]
         rw [map_natCast]
       have h2:ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (a:ZMod (q*D1))=(a0U:ZMod D1) :=
         congrArg Units.val ha
       have h3:(a0:ZMod D1)=(a0U:ZMod D1):=by
         have hv:((g0.1.val:ℕ):ZMod D)=g0.1:=ZMod.natCast_zmod_val g0.1
         change ((g0.1.val:ℤ):ZMod D1)=ZMod.castHom hD1D (ZMod D1) g0.1
         conv_rhs=>rw [← hv]
         rw [map_natCast,Int.cast_natCast]
       rw [h1,h2,h3,sub_self]
     obtain ⟨kx,hkx⟩:=ha_diff
     let x':ZMod q:=((D2_inv*kx:ℤ):ZMod q)
     have haOf_x':aOf x'=(a:ZMod (q*D1)):=by
       rw [haOf_int,← sub_eq_zero]
       have hv:(((a:ZMod (q*D1)).val:ℤ):ZMod (q*D1))=(a:ZMod (q*D1)):=by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
       rw [← hv,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
       have h1:a0+(D:ℤ)*(D2_inv*kx)-((a:ZMod (q*D1)).val:ℤ) = -(((q*D1:ℕ):ℤ)*(kD2*(D1:ℤ)*kx)):=by
         have hD_eq:(D:ℤ)=(D1:ℤ)*(D2:ℤ):=by exact_mod_cast hD_split.symm
         linear_combination -hkx+(D1:ℤ)*kx*hD2_inv+D2_inv*kx*hD_eq
       rw [h1];exact dvd_neg.mpr (dvd_mul_right _ _)
     let bU:(ZMod (q*D1))ˣ:=mU*a⁻¹
     have hb_D1:ZMod.unitsMap (dvd_mul_left D1 q) bU=d0U:=by
       dsimp only [bU,d0U];rw [map_mul,map_inv,hmU_D1,ha,one_mul]
     have hb_diff:(D1:ℤ)∣(((bU:ZMod (q*D1)).val:ℤ)-d0):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast]
       have h1:(((bU:ZMod (q*D1)).val:ℕ):ZMod D1) =ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (bU:ZMod (q*D1)):=by
         have hv:(((bU:ZMod (q*D1)).val:ℕ):ZMod (q*D1))=(bU:ZMod (q*D1)):=ZMod.natCast_zmod_val _
         conv_rhs=>rw [← hv]
         rw [map_natCast]
       have h2:ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (bU:ZMod (q*D1))=(d0U:ZMod D1) :=
         congrArg Units.val hb_D1
       have h3:(d0:ZMod D1)=(d0U:ZMod D1):=by
         rw [hd0U_val]
         have hv:((g0.2.2.2.val:ℕ):ZMod D)=g0.2.2.2:=ZMod.natCast_zmod_val g0.2.2.2
         change ((g0.2.2.2.val:ℤ):ZMod D1)=ZMod.castHom hD1D (ZMod D1) g0.2.2.2
         conv_rhs=>rw [← hv]
         rw [map_natCast,Int.cast_natCast]
       rw [h1,h2,h3,sub_self]
     obtain ⟨ky,hky⟩:=hb_diff
     let y':ZMod q:=((D2_inv*ky:ℤ):ZMod q)
     have hdOf_y':dOf y'=(bU:ZMod (q*D1)):=by
       rw [hdOf_int,← sub_eq_zero]
       have hv:(((bU:ZMod (q*D1)).val:ℤ):ZMod (q*D1))=(bU:ZMod (q*D1)):=by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
       rw [← hv,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
       have h1:d0+(D:ℤ)*(D2_inv*ky)-((bU:ZMod (q*D1)).val:ℤ) = -(((q*D1:ℕ):ℤ)*(kD2*(D1:ℤ)*ky)):=by
         have hD_eq:(D:ℤ)=(D1:ℤ)*(D2:ℤ):=by exact_mod_cast hD_split.symm
         linear_combination -hky+(D1:ℤ)*ky*hD2_inv+D2_inv*ky*hD_eq
       rw [h1];exact dvd_neg.mpr (dvd_mul_right _ _)
     have hPxy:P x' y':=by
       dsimp only [P];rw [haOf_x',hdOf_y']
       change (a:ZMod (q*D1))*((mU:ZMod (q*D1))*((a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1))) =(m:ZMod (q*D1))
       rw [mul_left_comm,Units.mul_inv,mul_one];rfl
     refine ⟨(x',y'),mem_filter.mpr ⟨mem_univ _,hPxy⟩,?_⟩
     apply Units.ext
     exact haOf_x'
   · intro xy hxy
     rw [← eUnit_add,← eUnit_mul_right q D1 hD1_pos]
     apply eUnit_eq_of_dvd (q*D1) hM'_pos
     have hP:aOf xy.1*dOf xy.2=(m:ZMod (q*D1)):=(mem_filter.mp hxy).2
     let aU:(ZMod (q*D1))ˣ:=(isUnit_of_mul_isUnit_left (hP ▸ hm_unit)).unit
     have haU_val:(aU:ZMod (q*D1))=aOf xy.1:=rfl
     have h1:((q*D1:ℕ):ℤ)∣((D1:ℤ)*(xy.1.val:ℤ)-D2_inv*(((aU:ZMod (q*D1)).val:ℤ)-a0)):=by
       have hmod:((q*D1:ℕ):ℤ)∣(((aU:ZMod (q*D1)).val:ℤ)-(a0+(D:ℤ)*(xy.1.val:ℤ))):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,haU_val,sub_self]
       obtain ⟨t,ht⟩:=hmod
       have hD_eq:(D:ℤ)=(D1:ℤ)*(D2:ℤ):=by exact_mod_cast hD_split.symm
       have hcalc:(D1:ℤ)*(xy.1.val:ℤ)-D2_inv*(((aU:ZMod (q*D1)).val:ℤ)-a0) =((q*D1:ℕ):ℤ)*(kD2*(D1:ℤ)*(xy.1.val:ℤ)-D2_inv*t):=by linear_combination -(D1:ℤ)*(xy.1.val:ℤ)*hD2_inv-D2_inv*ht-D2_inv*(xy.1.val:ℤ)*hD_eq
       rw [hcalc];exact dvd_mul_right _ _
     have hdU_val:(mU*aU⁻¹:ZMod (q*D1))=dOf xy.2:=by
       apply aU.isUnit.mul_left_cancel
       rw [haU_val,hP]
       change (aU:ZMod (q*D1))*((mU:ZMod (q*D1))*((aU⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1))) =(m:ZMod (q*D1))
       rw [mul_left_comm,Units.mul_inv,mul_one];rfl
     have h2:((q*D1:ℕ):ℤ)∣((D1:ℤ)*(xy.2.val:ℤ) - D2_inv*(m*(((aU⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)-d0)):=by
       have hmod:((q*D1:ℕ):ℤ) ∣
           (m*(((aU⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)-(d0+(D:ℤ)*(xy.2.val:ℤ))):=by
         rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
         change (mU:ZMod (q*D1))*((aU⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1))-dOf xy.2=0
         rw [hdU_val,sub_self]
       obtain ⟨t,ht⟩:=hmod
       have hD_eq:(D:ℤ)=(D1:ℤ)*(D2:ℤ):=by exact_mod_cast hD_split.symm
       have hcalc:(D1:ℤ)*(xy.2.val:ℤ)-D2_inv*(m*(((aU⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)-d0) =((q*D1:ℕ):ℤ)*(kD2*(D1:ℤ)*(xy.2.val:ℤ)-D2_inv*t):=by linear_combination -(D1:ℤ)*(xy.2.val:ℤ)*hD2_inv-D2_inv*ht-D2_inv*(xy.2.val:ℤ)*hD_eq
       rw [hcalc];exact dvd_mul_right _ _
     have hcomb:(D1:ℤ)*((u.val:ℤ)*(xy.1.val:ℤ)+(v.val:ℤ)*(xy.2.val:ℤ)) - ((-(u.val:ℤ)*D2_inv*a0-(v.val:ℤ)*D2_inv*d0) +((u.val:ℤ)*D2_inv*((aU:ZMod (q*D1)).val:ℤ) +(v.val:ℤ)*D2_inv*m*(((aU⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ))) =(u.val:ℤ)*((D1:ℤ)*(xy.1.val:ℤ)-D2_inv*(((aU:ZMod (q*D1)).val:ℤ)-a0)) +(v.val:ℤ)*((D1:ℤ)*(xy.2.val:ℤ)-D2_inv*(m*(((aU⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)-d0)):=by ring
     rw [hcomb];exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
 have hfib_detect:∀ a:(ZMod (q*D1))ˣ,(if a∈Fib then (1:ℂ) else 0) =(1/(D1:ℂ))*∑ w:ZMod D1,eUnit (q*D1) ((w.val:ℤ)*(q:ℤ)*(((a:ZMod (q*D1)).val:ℤ)-a0)):=by
   intro a
   have hD10:(D1:ℂ)≠0:=by exact_mod_cast hD1_pos.ne'
   have h1:∑ w:ZMod D1,eUnit (q*D1) ((w.val:ℤ)*(q:ℤ)*(((a:ZMod (q*D1)).val:ℤ)-a0)) =∑ w:ZMod D1,eUnit D1 ((w.val:ℤ)*((ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (a:ZMod (q*D1))-(a0U:ZMod D1)).val:ℤ)):=by
     refine sum_congr rfl fun w _=>?_
     have hmul:eUnit (q*D1) ((w.val:ℤ)*(q:ℤ)*(((a:ZMod (q*D1)).val:ℤ)-a0)) =eUnit D1 ((w.val:ℤ)*(((a:ZMod (q*D1)).val:ℤ)-a0)):=by
       have heq:=eUnit_mul_right D1 q hq_pos ((w.val:ℤ)*(((a:ZMod (q*D1)).val:ℤ)-a0))
       have hcomm:D1*q=q*D1:=mul_comm D1 q
       rw [hcomm] at heq;rw [← heq];congr 1;ring
     rw [hmul]
     apply eUnit_eq_of_dvd D1 hD1_pos
     have hdvd:(D1:ℤ)∣((((a:ZMod (q*D1)).val:ℤ)-a0) - ((ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (a:ZMod (q*D1))-(a0U:ZMod D1)).val:ℤ)):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
       have ha1:(((a:ZMod (q*D1)).val:ℕ):ZMod D1) =ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (a:ZMod (q*D1)):=by
         have hv:(((a:ZMod (q*D1)).val:ℕ):ZMod (q*D1))=(a:ZMod (q*D1)):=ZMod.natCast_zmod_val _
         conv_rhs=>rw [← hv]
         rw [map_natCast]
       have ha2:(a0:ZMod D1)=(a0U:ZMod D1):=by
         have hv:((g0.1.val:ℕ):ZMod D)=g0.1:=ZMod.natCast_zmod_val g0.1
         change ((g0.1.val:ℤ):ZMod D1)=ZMod.castHom hD1D (ZMod D1) g0.1
         conv_rhs=>rw [← hv]
         rw [map_natCast,Int.cast_natCast]
       change (((a:ZMod (q*D1)).val:ℕ):ZMod D1)-(a0:ZMod D1) - (ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (a:ZMod (q*D1))-(a0U:ZMod D1))=0
       rw [ha1,ha2,sub_self]
     have hfac:(w.val:ℤ)*(((a:ZMod (q*D1)).val:ℤ)-a0) - (w.val:ℤ)*((ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (a:ZMod (q*D1))-(a0U:ZMod D1)).val:ℤ) =(w.val:ℤ)*((((a:ZMod (q*D1)).val:ℤ)-a0) - ((ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (a:ZMod (q*D1))-(a0U:ZMod D1)).val:ℤ)):=by ring
     rw [hfac];exact dvd_mul_of_dvd_right hdvd _
   simp only [h1,sum_eUnit_zmod,sub_eq_zero]
   have hiff:a∈Fib↔ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (a:ZMod (q*D1))=(a0U:ZMod D1):=by
     simp only [Fib,mem_filter,mem_univ,true_and,Units.ext_iff];rfl
   by_cases hmem:a∈Fib
   · rw [if_pos hmem,if_pos (hiff.mp hmem)];field_simp
   · rw [if_neg hmem,if_neg (fun h=>hmem (hiff.mpr h)),mul_zero]
 have hT_kloo:∀ u v:ZMod q,‖T u v‖≤(1/(D1:ℝ))*∑ w:ZMod D1,‖kloosterman (q*D1) ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)) ((v.val:ℤ)*D2_inv*m)‖:=by
   intro u v;rw [hT_eq_fib u v,norm_mul,norm_eUnit,one_mul]
   have hsum_eq:∑ a∈Fib,eUnit (q*D1) ((u.val:ℤ)*D2_inv*((a:ZMod (q*D1)).val:ℤ) +(v.val:ℤ)*D2_inv*m*(((a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)) =(1/(D1:ℂ))*∑ w:ZMod D1,eUnit (q*D1) (-(w.val:ℤ)*(q:ℤ)*a0) *kloosterman (q*D1) ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)) ((v.val:ℤ)*D2_inv*m):=by
     have h1:∑ a∈Fib,eUnit (q*D1) ((u.val:ℤ)*D2_inv*((a:ZMod (q*D1)).val:ℤ) +(v.val:ℤ)*D2_inv*m*(((a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)) =∑ a:(ZMod (q*D1))ˣ,(if a∈Fib then (1:ℂ) else 0) *eUnit (q*D1) ((u.val:ℤ)*D2_inv*((a:ZMod (q*D1)).val:ℤ) +(v.val:ℤ)*D2_inv*m*(((a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)):=by simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
     rw [h1];simp_rw [hfib_detect,mul_assoc,← mul_sum,sum_mul];rw [sum_comm]
     congr 1
     refine sum_congr rfl fun w _=>?_
     rw [kloosterman,mul_sum]
     refine sum_congr rfl fun a _=>?_
     rw [← eUnit_add,← eUnit_add]
     congr 1;ring
   rw [hsum_eq,norm_mul,norm_div,norm_one,Complex.norm_natCast]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   calc ‖∑ w:ZMod D1,eUnit (q*D1) (-(w.val:ℤ)*(q:ℤ)*a0) *
           kloosterman (q*D1) ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)) ((v.val:ℤ)*D2_inv*m)‖
       ≤ ∑ w:ZMod D1,‖eUnit (q*D1) (-(w.val:ℤ)*(q:ℤ)*a0) *kloosterman (q*D1) ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)) ((v.val:ℤ)*D2_inv*m)‖ :=norm_sum_le _ _
     _=∑ w:ZMod D1,‖kloosterman (q*D1) ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)) ((v.val:ℤ)*D2_inv*m)‖:=by
         refine sum_congr rfl fun w _=>by rw [norm_mul,norm_eUnit,one_mul]
 have hT00:T 0 0=(((totient q:ℝ)*((D1:ℝ)/(totient D1:ℝ)):ℝ):ℂ):=by
   rw [hT_eq_fib 0 0];simp only [ZMod.val_zero,Nat.cast_zero,neg_zero,zero_mul,sub_zero,add_zero,eUnit_zero,one_mul,sum_const,nsmul_eq_mul,mul_one]
   have hcard:=card_units_fiber_zmod q D1 hD1q a0U
   have hcast:((Fib.card:ℕ):ℂ)=(((Fib.card:ℕ):ℝ):ℂ):=by norm_cast
   rw [hcast,hcard]
 have hgcd_u:∀ (u:ℕ) (w:ℤ),Int.gcd ((u:ℤ)*D2_inv+w*(q:ℤ)) (q*D1)≤D1*Nat.gcd u q:=by
   intro u w
   have h1:Int.gcd ((u:ℤ)*D2_inv+w*(q:ℤ)) (q*D1) ∣
       Int.gcd ((u:ℤ)*D2_inv+w*(q:ℤ)) q*D1:=by
     have hdiv_all:∀ a b c:ℕ,Nat.gcd a (b*c)∣Nat.gcd a b*c:=by
       intro a b c;rw [← Nat.gcd_mul_right];exact Nat.dvd_gcd ((Nat.gcd_dvd_left a (b*c)).trans (dvd_mul_right a c)) (Nat.gcd_dvd_right a (b*c))
     exact hdiv_all _ q D1
   have hgcd_q:Int.gcd ((u:ℤ)*D2_inv+w*(q:ℤ)) q=Nat.gcd u q:=by
     have hshift:Int.gcd ((u:ℤ)*D2_inv+w*(q:ℤ)) q=Int.gcd ((u:ℤ)*D2_inv) q:=by
       apply Nat.dvd_antisymm
       · apply Nat.dvd_gcd _ (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
         have h1':(Int.gcd ((u:ℤ)*D2_inv+w*(q:ℤ)) q:ℤ)∣((u:ℤ)*D2_inv+w*(q:ℤ)) :=Int.gcd_dvd_left _ _
         have h2':(Int.gcd ((u:ℤ)*D2_inv+w*(q:ℤ)) q:ℤ)∣(q:ℤ):=Int.gcd_dvd_right _ _
         have h3':=dvd_sub h1' (dvd_mul_of_dvd_right h2' w)
         simpa [Int.natCast_dvd] using h3'
       · apply Nat.dvd_gcd _ (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
         have h1':(Int.gcd ((u:ℤ)*D2_inv) q:ℤ)∣((u:ℤ)*D2_inv):=Int.gcd_dvd_left _ _
         have h2':(Int.gcd ((u:ℤ)*D2_inv) q:ℤ)∣(q:ℤ):=Int.gcd_dvd_right _ _
         have h3':=dvd_add h1' (dvd_mul_of_dvd_right h2' w)
         simpa [Int.natCast_dvd] using h3'
     rw [hshift]
     change Nat.gcd ((u:ℤ)*D2_inv).natAbs q=Nat.gcd u q
     rw [Int.natAbs_mul,Int.natAbs_natCast]
     have hcop_q:Nat.Coprime D2_inv.natAbs q:=hD2inv_cop.coprime_dvd_right (dvd_mul_right q D1)
     exact hcop_q.gcd_mul_right_cancel u
   have hpos:0<Nat.gcd u q*D1:=Nat.mul_pos (Nat.gcd_pos_of_pos_right u hq_pos) hD1_pos
   rw [hgcd_q] at h1
   have hle:=Nat.le_of_dvd hpos h1
   linarith [mul_comm D1 (Nat.gcd u q)]
 have hTu0:∀ u:ZMod q,‖T u 0‖≤(D1:ℝ)*(Nat.gcd u.val q:ℝ):=by
   intro u
   have hk:=hT_kloo u 0
   have hram_eq:∀ w:ZMod D1,kloosterman (q*D1) ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ))
       (((0:ZMod q).val:ℤ)*D2_inv*m)=ramanujan (q*D1) ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)):=by
     intro w;simp [kloosterman,ramanujan]
   simp_rw [hram_eq] at hk
   calc ‖T u 0‖
       ≤ (1/(D1:ℝ))*∑ w:ZMod D1,(Int.gcd ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)) (q*D1):ℝ) :=hk.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun w _=>h_ram (q*D1) _) (by positivity))
     _≤(1/(D1:ℝ))*∑ _w:ZMod D1,((D1:ℝ)*(Nat.gcd u.val q:ℝ)):=by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         refine sum_le_sum fun w _=>?_
         exact_mod_cast hgcd_u u.val (w.val:ℤ)
     _=(D1:ℝ)*(Nat.gcd u.val q:ℝ):=by
         rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
         have hD10:(D1:ℝ)≠0:=by positivity
         field_simp
 have hT0v:∀ v:ZMod q,‖T 0 v‖≤(D1:ℝ)*(Nat.gcd v.val q:ℝ):=by
   intro v
   let FibD:Finset (ZMod (q*D1))ˣ :=univ.filter (fun b:(ZMod (q*D1))ˣ=>ZMod.unitsMap (dvd_mul_left D1 q) b=d0U)
   have hfibD_detect:∀ b:(ZMod (q*D1))ˣ,(if b∈FibD then (1:ℂ) else 0) =(1/(D1:ℂ))*∑ w:ZMod D1,eUnit (q*D1) ((w.val:ℤ)*(q:ℤ)*(((b:ZMod (q*D1)).val:ℤ)-d0)):=by
     intro b
     have hD10:(D1:ℂ)≠0:=by exact_mod_cast hD1_pos.ne'
     have h1:∑ w:ZMod D1,eUnit (q*D1) ((w.val:ℤ)*(q:ℤ)*(((b:ZMod (q*D1)).val:ℤ)-d0)) =∑ w:ZMod D1,eUnit D1 ((w.val:ℤ)*((ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (b:ZMod (q*D1))-(d0U:ZMod D1)).val:ℤ)):=by
       refine sum_congr rfl fun w _=>?_
       have hmul:eUnit (q*D1) ((w.val:ℤ)*(q:ℤ)*(((b:ZMod (q*D1)).val:ℤ)-d0)) =eUnit D1 ((w.val:ℤ)*(((b:ZMod (q*D1)).val:ℤ)-d0)):=by
         have heq:=eUnit_mul_right D1 q hq_pos ((w.val:ℤ)*(((b:ZMod (q*D1)).val:ℤ)-d0))
         have hcomm:D1*q=q*D1:=mul_comm D1 q
         rw [hcomm] at heq;rw [← heq];congr 1;ring
       rw [hmul]
       apply eUnit_eq_of_dvd D1 hD1_pos
       have hdvd:(D1:ℤ)∣((((b:ZMod (q*D1)).val:ℤ)-d0) - ((ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (b:ZMod (q*D1))-(d0U:ZMod D1)).val:ℤ)):=by
         rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
         have hb1:(((b:ZMod (q*D1)).val:ℕ):ZMod D1) =ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (b:ZMod (q*D1)):=by
           have hv:(((b:ZMod (q*D1)).val:ℕ):ZMod (q*D1))=(b:ZMod (q*D1)):=ZMod.natCast_zmod_val _
           conv_rhs=>rw [← hv]
           rw [map_natCast]
         have hb2:(d0:ZMod D1)=(d0U:ZMod D1):=by
           rw [hd0U_val]
           have hv:((g0.2.2.2.val:ℕ):ZMod D)=g0.2.2.2:=ZMod.natCast_zmod_val g0.2.2.2
           change ((g0.2.2.2.val:ℤ):ZMod D1)=ZMod.castHom hD1D (ZMod D1) g0.2.2.2
           conv_rhs=>rw [← hv]
           rw [map_natCast,Int.cast_natCast]
         change (((b:ZMod (q*D1)).val:ℕ):ZMod D1)-(d0:ZMod D1) - (ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (b:ZMod (q*D1))-(d0U:ZMod D1))=0
         rw [hb1,hb2,sub_self]
       have hfac:(w.val:ℤ)*(((b:ZMod (q*D1)).val:ℤ)-d0) - (w.val:ℤ)*((ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (b:ZMod (q*D1))-(d0U:ZMod D1)).val:ℤ) =(w.val:ℤ)*((((b:ZMod (q*D1)).val:ℤ)-d0) - ((ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (b:ZMod (q*D1))-(d0U:ZMod D1)).val:ℤ)):=by ring
       rw [hfac];exact dvd_mul_of_dvd_right hdvd _
     simp only [h1,sum_eUnit_zmod,sub_eq_zero]
     have hiff:b∈FibD↔ZMod.castHom (dvd_mul_left D1 q) (ZMod D1) (b:ZMod (q*D1))=(d0U:ZMod D1):=by simp only [FibD,mem_filter,mem_univ,true_and,Units.ext_iff];rfl
     by_cases hmem:b∈FibD
     · rw [if_pos hmem,if_pos (hiff.mp hmem)];field_simp
     · rw [if_neg hmem,if_neg (fun h=>hmem (hiff.mpr h)),mul_zero]
   rw [hT_eq_fib 0 v,norm_mul,norm_eUnit,one_mul]
   have hbij_fib:∑ a∈Fib,eUnit (q*D1) (((0:ZMod q).val:ℤ)*D2_inv*((a:ZMod (q*D1)).val:ℤ) +(v.val:ℤ)*D2_inv*m*(((a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)) =∑ b∈FibD,eUnit (q*D1) ((v.val:ℤ)*D2_inv*((b:ZMod (q*D1)).val:ℤ)):=by
     refine sum_bij (fun a _=>mU*a⁻¹) ?_ ?_ ?_ ?_
     · intro a ha
       simp only [Fib,FibD,mem_filter,mem_univ,true_and] at ha ⊢;rw [map_mul,map_inv,hmU_D1,ha,one_mul]
     · intro a1 _ a2 _ h
       exact inv_injective (mul_left_cancel h)
     · intro b hb
       simp only [FibD,mem_filter,mem_univ,true_and] at hb
       refine ⟨mU*b⁻¹,?_,?_⟩
       · simp only [Fib,mem_filter,mem_univ,true_and]
         rw [map_mul,map_inv,hmU_D1,hb,one_mul];dsimp only [d0U];exact inv_inv a0U
       · rw [mul_inv,inv_inv,mul_left_comm,← mul_assoc,inv_mul_cancel,one_mul]
     · intro a _
       simp only [ZMod.val_zero,Nat.cast_zero,zero_mul,zero_add]
       apply eUnit_eq_of_dvd (q*D1) hM'_pos
       have hmod:((q*D1:ℕ):ℤ) ∣
           (m*(((a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ) - (((mU*a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)):=by
         rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
         change (mU:ZMod (q*D1))*((a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)) - ((mU*a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1))=0
         rw [Units.val_mul,sub_self]
       have hfac:(v.val:ℤ)*D2_inv*m*(((a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ) - (v.val:ℤ)*D2_inv*(((mU*a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ) =(v.val:ℤ)*D2_inv*(m*(((a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ) - (((mU*a⁻¹:(ZMod (q*D1))ˣ):ZMod (q*D1)).val:ℤ)):=by ring
       rw [hfac];exact dvd_mul_of_dvd_right hmod _
   rw [hbij_fib]
   have hsum_eq:∑ b∈FibD,eUnit (q*D1) ((v.val:ℤ)*D2_inv*((b:ZMod (q*D1)).val:ℤ)) =(1/(D1:ℂ))*∑ w:ZMod D1,eUnit (q*D1) (-(w.val:ℤ)*(q:ℤ)*d0) *ramanujan (q*D1) ((v.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)):=by
     have h1:∑ b∈FibD,eUnit (q*D1) ((v.val:ℤ)*D2_inv*((b:ZMod (q*D1)).val:ℤ)) =∑ b:(ZMod (q*D1))ˣ,(if b∈FibD then (1:ℂ) else 0) *eUnit (q*D1) ((v.val:ℤ)*D2_inv*((b:ZMod (q*D1)).val:ℤ)):=by simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
     rw [h1];simp_rw [hfibD_detect,mul_assoc,← mul_sum,sum_mul];rw [sum_comm]
     congr 1
     refine sum_congr rfl fun w _=>?_
     rw [ramanujan,mul_sum]
     refine sum_congr rfl fun b _=>?_
     rw [← eUnit_add,← eUnit_add];congr 1;ring
   rw [hsum_eq,norm_mul,norm_div,norm_one,Complex.norm_natCast]
   calc (1/(D1:ℝ))*‖∑ w:ZMod D1,eUnit (q*D1) (-(w.val:ℤ)*(q:ℤ)*d0) *
           ramanujan (q*D1) ((v.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ))‖
       ≤ (1/(D1:ℝ))*∑ w:ZMod D1,‖ramanujan (q*D1) ((v.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ))‖:=by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         calc ‖∑ w:ZMod D1,_‖≤∑ w:ZMod D1,‖_‖:=norm_sum_le _ _
           _=_:=sum_congr rfl fun w _=>by rw [norm_mul,norm_eUnit,one_mul]
     _≤(1/(D1:ℝ))*∑ _w:ZMod D1,((D1:ℝ)*(Nat.gcd v.val q:ℝ)):=by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         refine sum_le_sum fun w _=>(h_ram (q*D1) _).trans (by exact_mod_cast hgcd_u v.val (w.val:ℤ))
     _=(D1:ℝ)*(Nat.gcd v.val q:ℝ):=by
         rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
         have hD10:(D1:ℝ)≠0:=by positivity
         field_simp
 have hTuv:∀ u v:ZMod q,‖T u v‖≤C_K*(D1:ℝ)^((9:ℝ)/8)*(Nat.gcd v.val q:ℝ)^((1:ℝ)/4)*(q:ℝ)^((7:ℝ)/8):=by
   intro u v
   have hgcd_v:Int.gcd ((v.val:ℤ)*D2_inv*m) (q*D1)≤D1*Nat.gcd v.val q:=by
     have h1:Int.gcd ((v.val:ℤ)*D2_inv*m) (q*D1)=Nat.gcd v.val (q*D1):=by
       change Nat.gcd ((v.val:ℤ)*D2_inv*m).natAbs (q*D1)=Nat.gcd v.val (q*D1)
       rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast];rw [hm_cop.gcd_mul_right_cancel,hD2inv_cop.gcd_mul_right_cancel]
     rw [h1]
     have hd:Nat.gcd v.val (q*D1)∣Nat.gcd v.val q*D1:=by
       rw [← Nat.gcd_mul_right];exact Nat.dvd_gcd ((Nat.gcd_dvd_left v.val (q*D1)).trans (dvd_mul_right v.val D1)) (Nat.gcd_dvd_right v.val (q*D1))
     have hpos:0<Nat.gcd v.val q*D1:=Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hq_pos) hD1_pos
     linarith [Nat.le_of_dvd hpos hd,mul_comm D1 (Nat.gcd v.val q)]
   have hterm:∀ w:ZMod D1,‖kloosterman (q*D1) ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)) ((v.val:ℤ)*D2_inv*m)‖ ≤ C_K*(D1:ℝ)^((9:ℝ)/8)*(Nat.gcd v.val q:ℝ)^((1:ℝ)/4)*(q:ℝ)^((7:ℝ)/8):=by
     intro w
     have hk:=h_kloo (q*D1) ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)) ((v.val:ℤ)*D2_inv*m)
     have hgcd_le:Nat.gcd (Int.gcd ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)) (q*D1))
         (Int.gcd ((v.val:ℤ)*D2_inv*m) (q*D1))≤D1*Nat.gcd v.val q :=
       (Nat.gcd_le_right _ (Nat.gcd_pos_of_pos_right _ hM'_pos)).trans hgcd_v
     have hpow_le:((Nat.gcd (Int.gcd ((u.val:ℤ)*D2_inv+(w.val:ℤ)*(q:ℤ)) (q*D1)) (Int.gcd ((v.val:ℤ)*D2_inv*m) (q*D1)):ℝ)^((1:ℝ)/4)) ≤ ((D1:ℝ)*(Nat.gcd v.val q:ℝ))^((1:ℝ)/4):=by apply rpow_le_rpow (by positivity) (by exact_mod_cast hgcd_le) (by norm_num)
     have hsplit1:((D1:ℝ)*(Nat.gcd v.val q:ℝ))^((1:ℝ)/4) =(D1:ℝ)^((1:ℝ)/4)*(Nat.gcd v.val q:ℝ)^((1:ℝ)/4) :=mul_rpow (by positivity) (by positivity)
     have hsplit2:((q*D1:ℕ):ℝ)^((7:ℝ)/8)=(q:ℝ)^((7:ℝ)/8)*(D1:ℝ)^((7:ℝ)/8):=by rw [Nat.cast_mul];exact mul_rpow (by positivity) (by positivity)
     have hD1_pow:(D1:ℝ)^((1:ℝ)/4)*(D1:ℝ)^((7:ℝ)/8)=(D1:ℝ)^((9:ℝ)/8):=by rw [← rpow_add (by positivity)];norm_num
     calc ‖kloosterman (q*D1) _ _‖
         ≤ C_K*((D1:ℝ)*(Nat.gcd v.val q:ℝ))^((1:ℝ)/4)*((q*D1:ℕ):ℝ)^((7:ℝ)/8):=by
           have h1:=mul_le_mul_of_nonneg_left hpow_le hCK_pos.le
           exact hk.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
       _=C_K*(D1:ℝ)^((9:ℝ)/8)*(Nat.gcd v.val q:ℝ)^((1:ℝ)/4)*(q:ℝ)^((7:ℝ)/8):=by
           rw [hsplit1,hsplit2];linear_combination C_K*(Nat.gcd v.val q:ℝ)^((1:ℝ)/4)*(q:ℝ)^((7:ℝ)/8)*hD1_pow
   calc ‖T u v‖
       ≤ (1/(D1:ℝ))*∑ _w:ZMod D1,(C_K*(D1:ℝ)^((9:ℝ)/8)*(Nat.gcd v.val q:ℝ)^((1:ℝ)/4)*(q:ℝ)^((7:ℝ)/8)) :=(hT_kloo u v).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun w _=>hterm w) (by positivity))
     _=C_K*(D1:ℝ)^((9:ℝ)/8)*(Nat.gcd v.val q:ℝ)^((1:ℝ)/4)*(q:ℝ)^((7:ℝ)/8):=by
         rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
         have hD10:(D1:ℝ)≠0:=by positivity
         field_simp
 exact ⟨hT00,hTu0,hT0v,hTuv⟩
private lemma sum_erase_zero_interval_fourier (q:ℕ) [NeZero q] (a b:ℤ) (w:ℕ→ℝ) : ∃ b':ℤ,b'-a+1≤(q:ℤ) ∧∑ u∈(univ:Finset (ZMod q)).erase 0,w u.val*‖∑ x∈Icc a b,eUnit q (-(u.val:ℤ)*x)‖ =∑ u∈Ico 1 q,w u*‖∑ x∈Icc a b',eUnit q ((u:ℤ)*x)‖:=by
 have hq_pos:0<q:=NeZero.pos q
 obtain ⟨b',hb',hred⟩:=interval_fourier_reduce q hq_pos a b
 refine ⟨b',hb',?_⟩
 refine sum_bij (fun u _=>u.val) ?_ ?_ ?_ ?_
 · intro u hu
   have hne:u≠0:=(mem_erase.mp hu).1
   exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h=>hne ((ZMod.val_eq_zero u).mp h)),ZMod.val_lt u⟩
 · intro u1 _ u2 _ h;exact (ZMod.val_injective q) h
 · intro u hu
   have ⟨_,hu2⟩:=mem_Ico.mp hu
   refine ⟨(u:ZMod q),mem_erase.mpr ⟨?_,mem_univ _⟩,ZMod.val_natCast_of_lt hu2⟩
   intro hz;have:=congrArg ZMod.val hz;rw [ZMod.val_natCast_of_lt hu2,ZMod.val_zero] at this;omega
 · intro u hu
   have hne:u≠0:=(mem_erase.mp hu).1
   have hpos:0<u.val:=Nat.pos_of_ne_zero (fun h=>hne ((ZMod.val_eq_zero u).mp h))
   rw [norm_sum_eUnit_neg,hred u.val hpos (ZMod.val_lt u)]
private lemma fourier_error_assemble (q:ℕ) [NeZero q] (R D D1:ℕ) (hD_pos:1≤D) (hD1_pos:0<D1) (C_K:ℝ) (hCK_pos:0<C_K) (I_card J_card:ℕ) (S_card:ℕ) (Ihat Jhat:ZMod q→ℂ) (T:ZMod q→ZMod q→ℂ) (hI_approx:|(I_card:ℝ)-2*(R:ℝ)/(D:ℝ)|≤2) (hJ_approx:|(J_card:ℝ)-2*(R:ℝ)/(D:ℝ)|≤2) (hI0:Ihat 0=(I_card:ℂ)) (hJ0:Jhat 0=(J_card:ℂ)) (hfour:(S_card:ℂ)=(1/((q:ℂ)^2))*∑ u:ZMod q,∑ v:ZMod q,Ihat u*Jhat v*T u v) (hT00:T 0 0=(((totient q:ℝ)*((D1:ℝ)/(totient D1:ℝ)):ℝ):ℂ)) (hTu0:∀ u:ZMod q,‖T u 0‖≤(D1:ℝ)*(Nat.gcd u.val q:ℝ)) (hT0v:∀ v:ZMod q,‖T 0 v‖≤(D1:ℝ)*(Nat.gcd v.val q:ℝ)) (hTuv:∀ u v:ZMod q,‖T u v‖≤C_K*(D1:ℝ)^((9:ℝ)/8)*(Nat.gcd v.val q:ℝ)^((1:ℝ)/4)*(q:ℝ)^((7:ℝ)/8)) (hIhat_sum:∑ u∈(univ:Finset (ZMod q)).erase 0,‖Ihat u‖≤2*(q:ℝ)*(log (q:ℝ)+1)) (hIhat_gcd1:∑ u∈(univ:Finset (ZMod q)).erase 0,(Nat.gcd u.val q:ℝ)*‖Ihat u‖ ≤ 2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)) (hJhat_gcd1:∑ v∈(univ:Finset (ZMod q)).erase 0,(Nat.gcd v.val q:ℝ)*‖Jhat v‖ ≤ 2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)) (hJhat_gcd:∑ v∈(univ:Finset (ZMod q)).erase 0,((Nat.gcd v.val q:ℝ)^((1:ℝ)/4))*‖Jhat v‖ ≤ 2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)) :
   |(S_card:ℝ) - (4*(R:ℝ)^2/(D:ℝ)^2)*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))| ≤ (12*(R:ℝ)/(D:ℝ)+4)*(D1:ℝ)/(q:ℝ) +(8*(R:ℝ)/(D:ℝ)+8)*(D1:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)/(q:ℝ) +4*C_K*(D1:ℝ)^((9:ℝ)/8)*(q:ℝ)^((7:ℝ)/8)*(log (q:ℝ)+1)^2*(q.divisors.card:ℝ):=by
 have hq_pos:0<q:=NeZero.pos q
 let E_u0:ℂ:=∑ u∈(univ:Finset (ZMod q)).erase 0,Ihat u*Jhat 0*T u 0
 let E_0v:ℂ:=∑ v∈(univ:Finset (ZMod q)).erase 0,Ihat 0*Jhat v*T 0 v
 let E_uv:ℂ:=∑ u∈(univ:Finset (ZMod q)).erase 0,∑ v∈(univ:Finset (ZMod q)).erase 0,Ihat u*Jhat v*T u v
 have hsplit_four:(S_card:ℂ) - (1/((q:ℂ)^2))*(Ihat 0*Jhat 0*T 0 0) =(1/((q:ℂ)^2))*(E_u0+E_0v+E_uv):=by
   rw [hfour]
   have hsum_split:(∑ u:ZMod q,∑ v:ZMod q,Ihat u*Jhat v*T u v) =Ihat 0*Jhat 0*T 0 0+(E_u0+E_0v+E_uv):=by
     have h1:=add_sum_erase univ (fun u:ZMod q=>∑ v:ZMod q,Ihat u*Jhat v*T u v) (mem_univ 0)
     rw [← h1]
     have h2:=add_sum_erase univ (fun v:ZMod q=>Ihat 0*Jhat v*T 0 v) (mem_univ 0)
     rw [← h2]
     have h3:∑ u∈(univ:Finset (ZMod q)).erase 0,∑ v:ZMod q,Ihat u*Jhat v*T u v =E_u0+E_uv:=by
       dsimp only [E_u0,E_uv];rw [← sum_add_distrib]
       refine sum_congr rfl fun u _=>?_
       exact (add_sum_erase univ (fun v:ZMod q=>Ihat u*Jhat v*T u v) (mem_univ 0)).symm
     rw [h3];ring
   rw [hsum_split];ring
 have hI_le:(I_card:ℝ)≤2*(R:ℝ)/(D:ℝ)+2:=(abs_le.mp hI_approx).2 |> fun h=>by linarith
 have hJ_le:(J_card:ℝ)≤2*(R:ℝ)/(D:ℝ)+2:=(abs_le.mp hJ_approx).2 |> fun h=>by linarith
 have hIJ_diff:|(I_card:ℝ)*(J_card:ℝ)-4*(R:ℝ)^2/(D:ℝ)^2|≤12*(R:ℝ)/(D:ℝ)+4:=by
   have hfac:(I_card:ℝ)*(J_card:ℝ)-4*(R:ℝ)^2/(D:ℝ)^2 =((I_card:ℝ)-2*(R:ℝ)/(D:ℝ))*(J_card:ℝ) +(2*(R:ℝ)/(D:ℝ))*((J_card:ℝ)-2*(R:ℝ)/(D:ℝ)):=by ring
   rw [hfac]
   calc |_|≤|((I_card:ℝ)-2*(R:ℝ)/(D:ℝ))*(J_card:ℝ)| +
           |(2*(R:ℝ)/(D:ℝ))*((J_card:ℝ)-2*(R:ℝ)/(D:ℝ))|:=abs_add_le _ _
     _=|(I_card:ℝ)-2*(R:ℝ)/(D:ℝ)| *(J_card:ℝ) +(2*(R:ℝ)/(D:ℝ))*|(J_card:ℝ)-2*(R:ℝ)/(D:ℝ)|:=by rw [abs_mul,abs_mul,abs_of_nonneg (a:=(J_card:ℝ)) (Nat.cast_nonneg _),abs_of_nonneg (a:=2*(R:ℝ)/(D:ℝ)) (by positivity)]
     _≤2*(2*(R:ℝ)/(D:ℝ)+2)+(2*(R:ℝ)/(D:ℝ))*2:=by
         have ha:|(I_card:ℝ)-2*(R:ℝ)/(D:ℝ)| *(J_card:ℝ)≤2*(2*(R:ℝ)/(D:ℝ)+2) :=mul_le_mul hI_approx hJ_le (Nat.cast_nonneg _) (by norm_num)
         have hb:(2*(R:ℝ)/(D:ℝ))*|(J_card:ℝ)-2*(R:ℝ)/(D:ℝ)|≤(2*(R:ℝ)/(D:ℝ))*2 :=mul_le_mul_of_nonneg_left hJ_approx (by positivity)
         linarith
     _≤12*(R:ℝ)/(D:ℝ)+4:=by
         have hRD:(0:ℝ)≤(R:ℝ)/(D:ℝ):=by positivity
         have hL:2*(2*(R:ℝ)/(D:ℝ)+2)+(2*(R:ℝ)/(D:ℝ))*2 =8*((R:ℝ)/(D:ℝ))+4:=by ring
         have hR':12*(R:ℝ)/(D:ℝ)+4=12*((R:ℝ)/(D:ℝ))+4:=by ring
         linarith
 have hT00_div_le:((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))≤(D1:ℝ)/(q:ℝ):=by
   have htot_le:(totient q:ℝ)≤(q:ℝ):=by exact_mod_cast Nat.totient_le q
   have htot1_ge:(1:ℝ)≤(totient D1:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hD1_pos
   have h1:(totient q:ℝ)/(q:ℝ)^2≤1/(q:ℝ):=by
     have hqR:(0:ℝ)<(q:ℝ):=by positivity
     rw [div_le_div_iff₀ (sq_pos_of_pos hqR) hqR];nlinarith
   have h2:(D1:ℝ)/(totient D1:ℝ)≤(D1:ℝ):=div_le_self (by positivity) htot1_ge
   calc ((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))
       ≤ (1/(q:ℝ))*(D1:ℝ):=mul_le_mul h1 h2 (by positivity) (by positivity)
     _=(D1:ℝ)/(q:ℝ):=by ring
 have hEu0_bnd:‖E_u0‖≤(2*(R:ℝ)/(D:ℝ)+2)*(D1:ℝ)*(2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)):=by
   calc ‖E_u0‖≤∑ u∈(univ:Finset (ZMod q)).erase 0,‖Ihat u*Jhat 0*T u 0‖:=norm_sum_le _ _
     _≤∑ u∈(univ:Finset (ZMod q)).erase 0,((J_card:ℝ)*(D1:ℝ))*((Nat.gcd u.val q:ℝ)*‖Ihat u‖):=by
         refine sum_le_sum fun u _=>?_
         rw [norm_mul,norm_mul,hJ0,Complex.norm_natCast]
         have hnn1:0≤‖Ihat u‖*(J_card:ℝ):=mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
         calc ‖Ihat u‖*(J_card:ℝ)*‖T u 0‖
             ≤ ‖Ihat u‖*(J_card:ℝ)*((D1:ℝ)*(Nat.gcd u.val q:ℝ)):=mul_le_mul_of_nonneg_left (hTu0 u) hnn1
           _=(J_card:ℝ)*(D1:ℝ)*((Nat.gcd u.val q:ℝ)*‖Ihat u‖):=by ring
     _=((J_card:ℝ)*(D1:ℝ))*∑ u∈(univ:Finset (ZMod q)).erase 0,(Nat.gcd u.val q:ℝ)*‖Ihat u‖:=by rw [← mul_sum]
     _≤(2*(R:ℝ)/(D:ℝ)+2)*(D1:ℝ)*(2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)):=by
         apply mul_le_mul (mul_le_mul_of_nonneg_right hJ_le (Nat.cast_nonneg _)) hIhat_gcd1
           (sum_nonneg fun _ _=>mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (by positivity)
 have hE0v_bnd:‖E_0v‖≤(2*(R:ℝ)/(D:ℝ)+2)*(D1:ℝ)*(2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)):=by
   calc ‖E_0v‖≤∑ v∈(univ:Finset (ZMod q)).erase 0,‖Ihat 0*Jhat v*T 0 v‖:=norm_sum_le _ _
     _≤∑ v∈(univ:Finset (ZMod q)).erase 0,((I_card:ℝ)*(D1:ℝ))*((Nat.gcd v.val q:ℝ)*‖Jhat v‖):=by
         refine sum_le_sum fun v _=>?_
         rw [norm_mul,norm_mul,hI0,Complex.norm_natCast]
         have hnn1:0≤(I_card:ℝ)*‖Jhat v‖:=mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
         calc (I_card:ℝ)*‖Jhat v‖*‖T 0 v‖
             ≤ (I_card:ℝ)*‖Jhat v‖*((D1:ℝ)*(Nat.gcd v.val q:ℝ)):=mul_le_mul_of_nonneg_left (hT0v v) hnn1
           _=(I_card:ℝ)*(D1:ℝ)*((Nat.gcd v.val q:ℝ)*‖Jhat v‖):=by ring
     _=((I_card:ℝ)*(D1:ℝ))*∑ v∈(univ:Finset (ZMod q)).erase 0,(Nat.gcd v.val q:ℝ)*‖Jhat v‖:=by rw [← mul_sum]
     _≤(2*(R:ℝ)/(D:ℝ)+2)*(D1:ℝ)*(2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)):=by
         apply mul_le_mul (mul_le_mul_of_nonneg_right hI_le (Nat.cast_nonneg _)) hJhat_gcd1
           (sum_nonneg fun _ _=>mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (by positivity)
 have hEuv_bnd:‖E_uv‖ ≤ C_K*(D1:ℝ)^((9:ℝ)/8)*(q:ℝ)^((7:ℝ)/8) *(2*(q:ℝ)*(log (q:ℝ)+1))*(2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)):=by
   let K0:ℝ:=C_K*(D1:ℝ)^((9:ℝ)/8)*(q:ℝ)^((7:ℝ)/8)
   have hK0_nn:0≤K0:=by positivity
   calc ‖E_uv‖
       ≤ ∑ u∈(univ:Finset (ZMod q)).erase 0,∑ v∈(univ:Finset (ZMod q)).erase 0,‖Ihat u*Jhat v*T u v‖ :=(norm_sum_le _ _).trans (sum_le_sum fun u _=>norm_sum_le _ _)
     _≤∑ u∈(univ:Finset (ZMod q)).erase 0,∑ v∈(univ:Finset (ZMod q)).erase 0,K0*‖Ihat u‖*(((Nat.gcd v.val q:ℝ)^((1:ℝ)/4))*‖Jhat v‖):=by
         refine sum_le_sum fun u _=>sum_le_sum fun v _=>?_
         rw [norm_mul,norm_mul]
         have hnn:0≤‖Ihat u‖*‖Jhat v‖:=mul_nonneg (norm_nonneg _) (norm_nonneg _)
         calc ‖Ihat u‖*‖Jhat v‖*‖T u v‖
             ≤ ‖Ihat u‖*‖Jhat v‖*(K0*(Nat.gcd v.val q:ℝ)^((1:ℝ)/4)):=by
               apply mul_le_mul_of_nonneg_left _ hnn
               have:=hTuv u v;dsimp only [K0];linarith
           _=K0*‖Ihat u‖*(((Nat.gcd v.val q:ℝ)^((1:ℝ)/4))*‖Jhat v‖):=by ring
     _=K0*(∑ u∈(univ:Finset (ZMod q)).erase 0,‖Ihat u‖) *(∑ v∈(univ:Finset (ZMod q)).erase 0,((Nat.gcd v.val q:ℝ)^((1:ℝ)/4))*‖Jhat v‖):=by simp_rw [← mul_sum,← sum_mul,mul_sum]
     _≤K0*(2*(q:ℝ)*(log (q:ℝ)+1)) *(2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)):=by
         have hlog_nn:0≤log (q:ℝ)+1:=by
           have:(1:ℝ)≤(q:ℝ):=by exact_mod_cast hq_pos
           linarith [log_nonneg this]
         have h1:=mul_le_mul_of_nonneg_left hIhat_sum hK0_nn
         exact mul_le_mul h1 hJhat_gcd
           (sum_nonneg fun _ _=>mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _))
           (by positivity)
 have hmain_real:((1/((q:ℂ)^2))*(Ihat 0*Jhat 0*T 0 0)) =((((I_card:ℝ)*(J_card:ℝ))*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ)):ℝ):ℂ):=by
   rw [hI0,hJ0,hT00];push_cast;ring
 have hreal_diff:|(S_card:ℝ) - ((I_card:ℝ)*(J_card:ℝ))*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))| ≤ (1/((q:ℝ)^2))*(‖E_u0‖+‖E_0v‖+‖E_uv‖):=by
   have hnorm:‖((S_card:ℝ) - ((I_card:ℝ)*(J_card:ℝ))*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ)):ℂ)‖ =
       |(S_card:ℝ) -
       ((I_card:ℝ)*(J_card:ℝ))*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))|:=by
     have hcast:((S_card:ℝ) - ((I_card:ℝ)*(J_card:ℝ))*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ)):ℂ) =(((S_card:ℝ) - ((I_card:ℝ)*(J_card:ℝ))*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ)):ℝ):ℂ):=by push_cast;rfl
     rw [hcast,Complex.norm_real,norm_eq_abs]
   rw [← hnorm]
   have heqC:((S_card:ℝ) - ((I_card:ℝ)*(J_card:ℝ))*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ)):ℂ) =(1/((q:ℂ)^2))*(E_u0+E_0v+E_uv):=by rw [← hsplit_four,hmain_real];push_cast;rfl
   rw [heqC,norm_mul,norm_div,norm_one,norm_pow,Complex.norm_natCast]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   linarith [norm_add_le (E_u0+E_0v) E_uv,norm_add_le E_u0 E_0v]
 have htri:|(S_card:ℝ) - (4*(R:ℝ)^2/(D:ℝ)^2)*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))| ≤
     |(S_card:ℝ) - ((I_card:ℝ)*(J_card:ℝ))*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))| +
     |((I_card:ℝ)*(J_card:ℝ)-4*(R:ℝ)^2/(D:ℝ)^2) *(((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ)))|:=by
   have h1:=abs_add_le
     ((S_card:ℝ) - ((I_card:ℝ)*(J_card:ℝ))*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ)))
     (((I_card:ℝ)*(J_card:ℝ)-4*(R:ℝ)^2/(D:ℝ)^2) *(((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))))
   have heq:(S_card:ℝ) - (4*(R:ℝ)^2/(D:ℝ)^2)*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ)) =((S_card:ℝ) - ((I_card:ℝ)*(J_card:ℝ))*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))) +(((I_card:ℝ)*(J_card:ℝ)-4*(R:ℝ)^2/(D:ℝ)^2) *(((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ)))):=by ring
   rw [heq];exact h1
 have hpartA:|((I_card:ℝ)*(J_card:ℝ)-4*(R:ℝ)^2/(D:ℝ)^2) *(((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ)))| ≤ (12*(R:ℝ)/(D:ℝ)+4)*(D1:ℝ)/(q:ℝ):=by
   rw [abs_mul,abs_of_nonneg (a:=((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))) (by positivity)]
   calc _≤(12*(R:ℝ)/(D:ℝ)+4)*((D1:ℝ)/(q:ℝ)) :=
         mul_le_mul hIJ_diff hT00_div_le (by positivity) (by positivity)
     _=(12*(R:ℝ)/(D:ℝ)+4)*(D1:ℝ)/(q:ℝ):=by ring
 have hqR_ne:(q:ℝ)≠0:=by positivity
 have hpartB:(1/((q:ℝ)^2))*(‖E_u0‖+‖E_0v‖) ≤ (8*(R:ℝ)/(D:ℝ)+8)*(D1:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)/(q:ℝ):=by
   have hsum:‖E_u0‖+‖E_0v‖ ≤ 2*((2*(R:ℝ)/(D:ℝ)+2)*(D1:ℝ)*(2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ))):=by linarith
   calc (1/((q:ℝ)^2))*(‖E_u0‖+‖E_0v‖)
       ≤ (1/((q:ℝ)^2))*(2*((2*(R:ℝ)/(D:ℝ)+2)*(D1:ℝ) *(2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)))) :=mul_le_mul_of_nonneg_left hsum (by positivity)
     _=(8*(R:ℝ)/(D:ℝ)+8)*(D1:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)/(q:ℝ):=by field_simp;ring
 have hpartC:(1/((q:ℝ)^2))*‖E_uv‖ ≤ 4*C_K*(D1:ℝ)^((9:ℝ)/8)*(q:ℝ)^((7:ℝ)/8)*(log (q:ℝ)+1)^2*(q.divisors.card:ℝ):=by
   calc (1/((q:ℝ)^2))*‖E_uv‖
       ≤ (1/((q:ℝ)^2))*(C_K*(D1:ℝ)^((9:ℝ)/8)*(q:ℝ)^((7:ℝ)/8) *(2*(q:ℝ)*(log (q:ℝ)+1))*(2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ))) :=mul_le_mul_of_nonneg_left hEuv_bnd (by positivity)
     _=4*C_K*(D1:ℝ)^((9:ℝ)/8)*(q:ℝ)^((7:ℝ)/8)*(log (q:ℝ)+1)^2*(q.divisors.card:ℝ):=by field_simp;ring
 linarith
lemma fixed_c_count_bound (h_ram:∀ (q:ℕ) [NeZero q] (u:ℤ),‖ramanujan q u‖≤(Int.gcd u q:ℝ)) (C_K:ℝ) (hCK_pos:0<C_K) (h_kloo:∀ (q:ℕ) [NeZero q] (u v:ℤ),‖kloosterman q u v‖≤C_K*((Nat.gcd (Int.gcd u q) (Int.gcd v q):ℝ)^((1:ℝ)/4))*(q:ℝ)^((7:ℝ)/8)) (h_fsum:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖≤2*(q:ℝ)*(log q+1)) (h_fgcd:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,((Nat.gcd u q:ℝ)^((1:ℝ)/4))*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ)) (h_fgcd1:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,(Nat.gcd u q:ℝ)*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ)) (R D:ℕ) (_hR:1≤R) (hD:Squarefree D) (g0:ZMod D × ZMod D × ZMod D × ZMod D) (hg0:g0.1*g0.2.2.2-g0.2.1*g0.2.2.1=1) (c:ℤ) (hc_ne:c≠0) (hc_mod:(c:ZMod D)=g0.2.2.1) :
   let q:=c.natAbs
   let D1:=Nat.gcd g0.2.2.1.val D
   |((SliceC R D g0 c).card:ℝ) - (4*(R:ℝ)^2/(D:ℝ)^2)*((totient q:ℝ)/(q:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))| ≤ (12*(R:ℝ)/(D:ℝ)+4)*(D1:ℝ)/(q:ℝ) +(8*(R:ℝ)/(D:ℝ)+8)*(D1:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ)/(q:ℝ) +4*C_K*(D1:ℝ)^((9:ℝ)/8)*(q:ℝ)^((7:ℝ)/8)*(log (q:ℝ)+1)^2*(q.divisors.card:ℝ):=by
 classical
 intro q D1
 have hD_pos:1≤D:=Nat.pos_of_ne_zero hD.ne_zero
 have:NeZero D:=⟨hD.ne_zero⟩
 have hq_pos:0<q:=Int.natAbs_pos.mpr hc_ne
 have:NeZero q:=⟨hq_pos.ne'⟩
 have hD1_eq:D1=Nat.gcd q D:=by
   apply Nat.dvd_antisymm
   · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
     have h1:(D:ℤ)∣(c-(g0.2.2.1.val:ℤ)):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hc_mod,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
     have hD1Z:(D1:ℤ)∣(c-(g0.2.2.1.val:ℤ)) :=(by exact_mod_cast Nat.gcd_dvd_right g0.2.2.1.val D:(D1:ℤ)∣D).trans h1
     have hD1c0:(D1:ℤ)∣(g0.2.2.1.val:ℤ):=by exact_mod_cast Nat.gcd_dvd_left g0.2.2.1.val D
     have hD1c:(D1:ℤ)∣c:=by
       have:=dvd_add hD1Z hD1c0;simpa using this
     exact Int.natCast_dvd.mp hD1c
   · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
     have h1:(D:ℤ)∣(c-(g0.2.2.1.val:ℤ)):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hc_mod,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
     have hgZ:(Nat.gcd q D:ℤ)∣(c-(g0.2.2.1.val:ℤ)) :=(by exact_mod_cast Nat.gcd_dvd_right q D:(Nat.gcd q D:ℤ)∣D).trans h1
     have hgc:(Nat.gcd q D:ℤ)∣c:=Int.natCast_dvd.mpr (Nat.gcd_dvd_left q D)
     have hgc0:(Nat.gcd q D:ℤ)∣(g0.2.2.1.val:ℤ):=by
       have:=dvd_sub hgc hgZ;simpa using this
     exact_mod_cast hgc0
 have hD1D:D1∣D:=Nat.gcd_dvd_right _ _
 have hD1q:D1∣q:=hD1_eq ▸ Nat.gcd_dvd_left q D
 have hD1_pos:0<D1:=Nat.pos_of_dvd_of_pos hD1D hD_pos
 have:NeZero D1:=⟨hD1_pos.ne'⟩
 let D2:ℕ:=D/D1
 have hD_split:D1*D2=D:=Nat.mul_div_cancel' hD1D
 have hD2_pos:0<D2:=Nat.pos_of_ne_zero (fun h=>hD.ne_zero (by rw [← hD_split,h,mul_zero]))
 have hcop_D1D2:Nat.Coprime D1 D2:=by
   rw [Nat.coprime_iff_gcd_eq_one]
   by_contra hne
   let p:=(Nat.gcd D1 D2).minFac
   have hp:p.Prime:=Nat.minFac_prime hne
   have hp1:p∣D1:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_left D1 D2)
   have hp2:p∣D2:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right D1 D2)
   exact hp.not_isUnit (hD p (hD_split ▸ mul_dvd_mul hp1 hp2))
 have hcop_D2q:Nat.Coprime D2 q:=by
   rw [Nat.coprime_iff_gcd_eq_one]
   by_contra hne
   let p:=(Nat.gcd D2 q).minFac
   have hp:p.Prime:=Nat.minFac_prime hne
   have hp2:p∣D2:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_left D2 q)
   have hpq:p∣q:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right D2 q)
   have hpD:p∣D:=hp2.trans (hD_split ▸ dvd_mul_left D2 D1)
   have hpD1:p∣D1:=hD1_eq ▸ Nat.dvd_gcd hpq hpD
   exact hp.not_isUnit (hD p (hD_split ▸ mul_dvd_mul hpD1 hp2))
 let M':ℕ:=q*D1
 have hM'_pos:0<M':=Nat.mul_pos hq_pos hD1_pos
 have:NeZero M':=⟨hM'_pos.ne'⟩
 have hcop_D2M':Nat.Coprime D2 M':=hcop_D2q.mul_right hcop_D1D2.symm
 let a0:ℤ:=g0.1.val
 let b0:ℤ:=g0.2.1.val
 let d0:ℤ:=g0.2.2.2.val
 let m:ℤ:=1+b0*c
 have hm_cop:Nat.Coprime m.natAbs M':=by
   rw [Nat.coprime_iff_gcd_eq_one]
   by_contra hne
   let p:=(Nat.gcd m.natAbs M').minFac
   have hp:p.Prime:=Nat.minFac_prime hne
   have hpm:(p:ℤ)∣m:=Int.natCast_dvd.mpr ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
   have hpM:p∣M':=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
   have hpq:p∣q:=by
     rcases hp.dvd_mul.mp hpM with h | h
     · exact h
     · exact h.trans hD1q
   have hpc:(p:ℤ)∣c:=Int.natCast_dvd.mpr hpq
   have hp1:(p:ℤ)∣1:=by
     have:=dvd_sub hpm (dvd_mul_of_dvd_right hpc b0)
     simpa [m] using this
   exact hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast hp1))
 have hm_unit:IsUnit (m:ZMod M'):=by
   have hcop_sign:IsCoprime m (M':ℤ):=Int.isCoprime_iff_gcd_eq_one.mpr hm_cop
   obtain ⟨u,v,huv⟩:=hcop_sign
   have hmul:(m:ZMod M')*(u:ZMod M')=1:=by
     have h1:=congrArg (Int.cast (R:=ZMod M')) huv
     simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,add_zero,Int.cast_one] at h1;rw [mul_comm];exact h1
   exact ⟨⟨(m:ZMod M'),(u:ZMod M'),hmul,by rw [mul_comm];exact hmul⟩,rfl⟩
 let xMin:ℤ:=(-(R:ℤ)-a0+(D:ℤ)-1)/(D:ℤ)
 let xMax:ℤ:=((R:ℤ)-a0)/(D:ℤ)
 let yMin:ℤ:=(-(R:ℤ)-d0+(D:ℤ)-1)/(D:ℤ)
 let yMax:ℤ:=((R:ℤ)-d0)/(D:ℤ)
 let I:Finset ℤ:=Icc xMin xMax
 let J:Finset ℤ:=Icc yMin yMax
 have hI_spec:=card_Icc_cong_approx R D hD_pos a0
 have hJ_spec:=card_Icc_cong_approx R D hD_pos d0
 let aOf:ZMod q→ZMod M':=fun x'=>((a0+(D:ℤ)*(x'.val:ℤ):ℤ):ZMod M')
 let dOf:ZMod q→ZMod M':=fun y'=>((d0+(D:ℤ)*(y'.val:ℤ):ℤ):ZMod M')
 have haOf_int:∀ x:ℤ,aOf (x:ZMod q)=((a0+(D:ℤ)*x:ℤ):ZMod M'):=by
   intro x;dsimp only [aOf];rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
   have hq_dvd:(q:ℤ)∣(((x:ZMod q).val:ℤ)-x):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp
   have hfac:(a0+(D:ℤ)*((x:ZMod q).val:ℤ))-(a0+(D:ℤ)*x) =(D:ℤ)*(((x:ZMod q).val:ℤ)-x):=by ring
   rw [hfac,← hD_split]
   obtain ⟨t,ht⟩:=hq_dvd
   refine ⟨(D2:ℤ)*t,?_⟩
   dsimp only [M'];push_cast;rw [ht];ring
 have hdOf_int:∀ y:ℤ,dOf (y:ZMod q)=((d0+(D:ℤ)*y:ℤ):ZMod M'):=by
   intro y;dsimp only [dOf];rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
   have hq_dvd:(q:ℤ)∣(((y:ZMod q).val:ℤ)-y):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp
   have hfac:(d0+(D:ℤ)*((y:ZMod q).val:ℤ))-(d0+(D:ℤ)*y) =(D:ℤ)*(((y:ZMod q).val:ℤ)-y):=by ring
   rw [hfac,← hD_split]
   obtain ⟨t,ht⟩:=hq_dvd
   refine ⟨(D2:ℤ)*t,?_⟩
   dsimp only [M'];push_cast;rw [ht];ring
 let P:ZMod q→ZMod q→Prop:=fun x' y'=>aOf x'*dOf y'=(m:ZMod M')
 have hbij_slice:(SliceC R D g0 c).card =((I ×ˢ J).filter (fun xy=>P (xy.1:ZMod q) (xy.2:ZMod q))).card:=by
   symm
   refine card_bij (fun xy _=>(a0+(D:ℤ)*xy.1,d0+(D:ℤ)*xy.2)) ?_ ?_ ?_
   · intro xy hxy
     simp only [mem_filter,mem_product] at hxy
     obtain ⟨⟨hx,hy⟩,hP⟩:=hxy
     have ha_bnd:=(hI_spec.1 xy.1).mpr hx
     have hd_bnd:=(hJ_spec.1 xy.2).mpr hy
     have ha_mod:((a0+(D:ℤ)*xy.1:ℤ):ZMod D)=g0.1:=by simp [a0]
     have hd_mod:((d0+(D:ℤ)*xy.2:ℤ):ZMod D)=g0.2.2.2:=by simp [d0]
     have hM'_dvd:(M':ℤ)∣((a0+(D:ℤ)*xy.1)*(d0+(D:ℤ)*xy.2)-m):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,← haOf_int,← hdOf_int];exact sub_eq_zero.mpr hP
     have hD2_dvd:(D2:ℤ)∣((a0+(D:ℤ)*xy.1)*(d0+(D:ℤ)*xy.2)-m):=by
       have hD_dvd:(D:ℤ)∣((a0+(D:ℤ)*xy.1)*(d0+(D:ℤ)*xy.2)-m):=by
         rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,ha_mod,hd_mod];simp only [m,Int.cast_add,Int.cast_one,Int.cast_mul,b0,Int.cast_natCast,ZMod.natCast_zmod_val,hc_mod];linear_combination hg0
       exact (by rw [← hD_split];exact_mod_cast dvd_mul_left D2 D1:(D2:ℤ)∣D).trans hD_dvd
     have hqD_dvd:((q*D:ℕ):ℤ)∣((a0+(D:ℤ)*xy.1)*(d0+(D:ℤ)*xy.2)-m):=by
       have hmul_eq:q*D=M'*D2:=by dsimp only [M'];rw [← hD_split];ring
       rw [hmul_eq,Nat.cast_mul]
       have hcopZ:IsCoprime (M':ℤ) (D2:ℤ) :=Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop_D2M'.symm)
       exact hcopZ.mul_dvd hM'_dvd hD2_dvd
     have hcD_dvd:(c*(D:ℤ))∣((a0+(D:ℤ)*xy.1)*(d0+(D:ℤ)*xy.2)-(1+b0*c)):=by
       have h1:(c*(D:ℤ)).natAbs=q*D:=by rw [Int.natAbs_mul,Int.natAbs_natCast]
       have h2:(q*D)∣((a0+(D:ℤ)*xy.1)*(d0+(D:ℤ)*xy.2)-m).natAbs :=Int.natCast_dvd.mp hqD_dvd
       rw [← h1] at h2;exact Int.natAbs_dvd_natAbs.mp h2
     obtain ⟨k,hk⟩:=hcD_dvd
     have hsub1:(a0+(D:ℤ)*xy.1)*(d0+(D:ℤ)*xy.2)-1=c*(b0+(D:ℤ)*k):=by linarith
     have hcdvd:c∣((a0+(D:ℤ)*xy.1)*(d0+(D:ℤ)*xy.2)-1):=⟨b0+(D:ℤ)*k,hsub1⟩
     have hdiv:((a0+(D:ℤ)*xy.1)*(d0+(D:ℤ)*xy.2)-1)/c=b0+(D:ℤ)*k:=by rw [hsub1,Int.mul_ediv_cancel_left _ hc_ne]
     simp only [SliceC,mem_filter,mem_product,mem_Icc]
     refine ⟨⟨ha_bnd,hd_bnd⟩,hcdvd,ha_mod,?_,hd_mod⟩
     rw [hdiv];simp [b0]
   · intro xy1 _ xy2 _ heq
     have ⟨h1,h2⟩:=Prod.mk.inj heq
     have hDne:(D:ℤ)≠0:=by omega
     exact Prod.ext (mul_left_cancel₀ hDne (by linarith)) (mul_left_cancel₀ hDne (by linarith))
   · intro ad had
     simp only [SliceC,mem_filter,mem_product,mem_Icc] at had
     obtain ⟨⟨ha_bnd,hd_bnd⟩,hcdvd,ha_mod,hb_mod,hd_mod⟩:=had
     have hax:(D:ℤ)∣(ad.1-a0):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,ha_mod];simp [a0]
     have hdy:(D:ℤ)∣(ad.2-d0):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hd_mod];simp [d0]
     obtain ⟨x,hx⟩:=hax
     obtain ⟨y,hy⟩:=hdy
     have ha_eq:ad.1=a0+(D:ℤ)*x:=by linarith
     have hd_eq:ad.2=d0+(D:ℤ)*y:=by linarith
     refine ⟨(x,y),?_,Prod.ext ha_eq.symm hd_eq.symm⟩
     simp only [mem_filter,mem_product]
     refine ⟨⟨(hI_spec.1 x).mp (ha_eq ▸ ha_bnd),(hJ_spec.1 y).mp (hd_eq ▸ hd_bnd)⟩,?_⟩
     dsimp only [P];rw [haOf_int,hdOf_int,← ha_eq,← hd_eq,← sub_eq_zero,← Int.cast_mul,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
     have hb_dvd:(D:ℤ)∣((ad.1*ad.2-1)/c-b0):=by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hb_mod];simp [b0]
     obtain ⟨k,hk⟩:=hb_dvd
     have hmul_b:=Int.mul_ediv_cancel' hcdvd
     have hdiff:ad.1*ad.2-m=c*((D:ℤ)*k):=by
       dsimp only [m]
       have hk':(ad.1*ad.2-1)/c=b0+(D:ℤ)*k:=by linarith
       rw [hk'] at hmul_b;linarith
     have hM'dvd_cD:(M':ℤ)∣(c*(D:ℤ)):=by
       have h1:(q:ℤ)∣c:=Int.natCast_dvd.mpr dvd_rfl
       have h2:(D1:ℤ)∣(D:ℤ):=by exact_mod_cast hD1D
       dsimp only [M'];push_cast;exact mul_dvd_mul h1 h2
     rw [hdiff,← mul_assoc];exact dvd_mul_of_dvd_left hM'dvd_cD k
 let T:ZMod q→ZMod q→ℂ:=fun u v =>
   ∑ x':ZMod q,∑ y':ZMod q,
     if P x' y' then eUnit q ((u.val:ℤ)*(x'.val:ℤ)+(v.val:ℤ)*(y'.val:ℤ)) else 0
 let Ihat:ZMod q→ℂ:=fun u=>∑ x∈I,eUnit q (-(u.val:ℤ)*x)
 let Jhat:ZMod q→ℂ:=fun v=>∑ y∈J,eUnit q (-(v.val:ℤ)*y)
 have hfour:((SliceC R D g0 c).card:ℂ) =(1/((q:ℂ)^2))*∑ u:ZMod q,∑ v:ZMod q,Ihat u*Jhat v*T u v:=by
   rw [hbij_slice];exact fourier_count_2d q I J P
 obtain ⟨hT00,hTu0,hT0v,hTuv⟩:=fixed_c_char_sum_bounds h_ram C_K hCK_pos h_kloo D hD g0 hg0
   c hc_ne hc_mod q D1 D2 M' rfl hD1_eq hD1D hD1q hD_split hcop_D2q hcop_D2M' rfl hm_cop hm_unit
 have hIhat_sum:∑ u∈(univ:Finset (ZMod q)).erase 0,‖Ihat u‖≤2*(q:ℝ)*(log (q:ℝ)+1):=by
   obtain ⟨b',hb',hbij⟩:=sum_erase_zero_interval_fourier q xMin xMax (fun _=>1)
   simp only [one_mul] at hbij;exact hbij.le.trans (h_fsum q hq_pos xMin b' hb')
 have hIhat_gcd1:∑ u∈(univ:Finset (ZMod q)).erase 0,(Nat.gcd u.val q:ℝ)*‖Ihat u‖ ≤ 2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ):=by
   obtain ⟨b',hb',hbij⟩:=sum_erase_zero_interval_fourier q xMin xMax (fun u=>(Nat.gcd u q:ℝ))
   exact hbij.le.trans (h_fgcd1 q hq_pos xMin b' hb')
 have hJhat_gcd1:∑ v∈(univ:Finset (ZMod q)).erase 0,(Nat.gcd v.val q:ℝ)*‖Jhat v‖ ≤ 2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ):=by
   obtain ⟨b',hb',hbij⟩:=sum_erase_zero_interval_fourier q yMin yMax (fun v=>(Nat.gcd v q:ℝ))
   exact hbij.le.trans (h_fgcd1 q hq_pos yMin b' hb')
 have hJhat_gcd:∑ v∈(univ:Finset (ZMod q)).erase 0,((Nat.gcd v.val q:ℝ)^((1:ℝ)/4))*‖Jhat v‖ ≤ 2*(q:ℝ)*(log (q:ℝ)+1)*(q.divisors.card:ℝ):=by
   obtain ⟨b',hb',hbij⟩:=sum_erase_zero_interval_fourier q yMin yMax (fun v=>(Nat.gcd v q:ℝ)^((1:ℝ)/4))
   exact hbij.le.trans (h_fgcd q hq_pos yMin b' hb')
 have hI0:Ihat 0=(I.card:ℂ):=by simp [Ihat,eUnit_zero]
 have hJ0:Jhat 0=(J.card:ℂ):=by simp [Jhat,eUnit_zero]
 exact fourier_error_assemble q R D D1 hD_pos hD1_pos C_K hCK_pos I.card J.card (SliceC R D g0 c).card
   Ihat Jhat T hI_spec.2 hJ_spec.2 hI0 hJ0 hfour hT00 hTu0 hT0v hTuv hIhat_sum hIhat_gcd1 hJhat_gcd1 hJhat_gcd
noncomputable def AmbientSL2 (R C_small:ℕ):Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
   (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
noncomputable def CongSL2 (R C_small D:ℕ) (g0:ZMod D × ZMod D × ZMod D × ZMod D):Finset (ℤ × ℤ × ℤ) :=(AmbientSL2 R C_small).filter (fun acd =>(acd.1:ZMod D)=g0.1 ∧(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod D)=g0.2.1 ∧(acd.2.1:ZMod D)=g0.2.2.1 ∧(acd.2.2:ZMod D)=g0.2.2.2)
private lemma log_add_one_le_rpow (R:ℕ) (hR:1≤R) : log (R:ℝ)+1≤200*(R:ℝ)^((1:ℝ)/128):=by
 have hR1:(1:ℝ)≤(R:ℝ):=by exact_mod_cast hR
 have hRpos:(0:ℝ)<(R:ℝ):=by positivity
 set y:ℝ:=(R:ℝ)^((1:ℝ)/128)
 have hy1:(1:ℝ)≤y:=one_le_rpow hR1 (by norm_num)
 have hy_pos:(0:ℝ)<y:=by positivity
 have hlog_y:log y=((1:ℝ)/128)*log (R:ℝ):=log_rpow hRpos _
 have hle:log y≤y-1:=log_le_sub_one_of_pos hy_pos
 linarith
private lemma card_Ioc_cong_le (C_small R D:ℕ) (hD:1≤D) (c0:ZMod D) : ((Ioc C_small R).filter (fun c:ℕ=>(c:ZMod D)=c0)).card≤R/D+1:=by
 have:NeZero D:=⟨by omega⟩
 set S:=(Ioc C_small R).filter (fun c:ℕ=>(c:ZMod D)=c0)
 have hinj:Set.InjOn (fun c:ℕ=>c/D) (S:Set ℕ):=by
   intro c1 hc1 c2 hc2 hdiv
   have h1:(c1:ZMod D)=c0:=(mem_filter.mp hc1).2
   have h2:(c2:ZMod D)=c0:=(mem_filter.mp hc2).2
   have hmod:c1 % D=c2 % D:=by
     have hv1:((c1:ZMod D).val)=c1 % D:=ZMod.val_natCast D c1
     have hv2:((c2:ZMod D).val)=c2 % D:=ZMod.val_natCast D c2
     rw [← hv1,← hv2,h1,h2]
   dsimp only at hdiv
   have e1:=Nat.div_add_mod c1 D
   have e2:=Nat.div_add_mod c2 D
   rw [← e1,← e2,hdiv,hmod]
 have hmaps:Set.MapsTo (fun c:ℕ=>c/D) (S:Set ℕ) ((range (R/D+1)):Set ℕ):=by
   intro c hc
   have hle:c≤R:=(mem_Ioc.mp (mem_filter.mp hc).1).2
   exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
 calc S.card≤(range (R/D+1)).card:=card_le_card_of_injOn _ hmaps hinj
   _=R/D+1:=card_range _
private lemma prod_primeFactors_eq_of_squarefree (D:ℕ) (hD:Squarefree D) : ∏ r∈D.primeFactors,r=D:=by
 induction D using Nat.strongRecOn with
 | ind n ih =>
   by_cases hn0:n=0
   · subst hn0;exact absurd hD (by simp)
   by_cases hn1:n=1
   · subst hn1;simp
   let p:=n.minFac
   have hp:p.Prime:=Nat.minFac_prime hn1
   have hpn:p∣n:=Nat.minFac_dvd n
   let m:=n/p
   have hm_eq:n=p*m:=(Nat.mul_div_cancel' hpn).symm
   have hm_lt:m<n:=Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
   have hm_sf:Squarefree m:=hD.squarefree_of_dvd (hm_eq ▸ dvd_mul_left m p)
   have hpm:¬ p∣m:=by
     intro hdiv;exact hp.not_isUnit (hD p (hm_eq ▸ mul_dvd_mul_left p hdiv))
   have hpf:n.primeFactors=insert p m.primeFactors:=by
     rw [hm_eq,Nat.primeFactors_mul hp.ne_zero hm_sf.ne_zero,hp.primeFactors]
     ext x;simp
   have hp_not_mem:p∉m.primeFactors:=by rw [Nat.mem_primeFactors];intro ⟨_,hd,_⟩;exact hpm hd
   rw [hpf,prod_insert hp_not_mem,ih m hm_lt hm_sf,← hm_eq]
private lemma sl2_euler_prod_eq (D:ℕ) (hD:Squarefree D) : (1/(D:ℝ)^2)*(1/(D:ℝ))*(∏ r∈D.primeFactors,(1-1/(r:ℝ)^2)⁻¹) =1/(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1))):=by
 have hprod_nat:∏ r∈D.primeFactors,r=D:=prod_primeFactors_eq_of_squarefree D hD
 have hD_prod:(D:ℝ)=∏ r∈D.primeFactors,(r:ℝ):=by
   conv_lhs=>rw [← hprod_nat]
   rw [Nat.cast_prod]
 have hD_pos:(0:ℝ)<(D:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hD.ne_zero
 have hfactor_ne:∀ r∈D.primeFactors,(1-1/(r:ℝ)^2)≠0:=by
   intro r hr
   have hr2:(2:ℝ)≤(r:ℝ):=by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le
   have:1/(r:ℝ)^2<1:=by rw [div_lt_one (by positivity)];nlinarith
   linarith
 have hprod_ne:(∏ r∈D.primeFactors,(1-1/(r:ℝ)^2))≠0 :=prod_ne_zero_iff.mpr hfactor_ne
 have hcomb:(D:ℝ)^3*(∏ r∈D.primeFactors,(1-1/(r:ℝ)^2)) =∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)):=by
   rw [hD_prod,← prod_pow,← prod_mul_distrib]
   refine prod_congr rfl fun r hr=>?_
   have hr0:(r:ℝ)≠0:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).ne_zero
   field_simp
 rw [prod_inv_distrib,← hcomb];field_simp
private lemma gcd_neg_zmod_val (D:ℕ) [NeZero D] (c0:ZMod D) : Nat.gcd (-c0).val D=Nat.gcd c0.val D:=by
 have hsum:(D:ℤ)∣(((-c0).val:ℤ)+(c0.val:ℤ)):=by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,neg_add_cancel]
 apply Nat.dvd_antisymm
 · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
   have h1:(Nat.gcd (-c0).val D:ℤ)∣(((-c0).val:ℤ)+(c0.val:ℤ)) :=(by exact_mod_cast Nat.gcd_dvd_right (-c0).val D:(Nat.gcd (-c0).val D:ℤ)∣D).trans hsum
   have h2:(Nat.gcd (-c0).val D:ℤ)∣((-c0).val:ℤ):=by exact_mod_cast Nat.gcd_dvd_left (-c0).val D
   have h3:((Nat.gcd (-c0).val D:ℕ):ℤ)∣(c0.val:ℤ):=by
     have:=dvd_sub h1 h2;simpa using this
   exact Int.natCast_dvd_natCast.mp h3
 · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
   have h1:(Nat.gcd c0.val D:ℤ)∣(((-c0).val:ℤ)+(c0.val:ℤ)) :=(by exact_mod_cast Nat.gcd_dvd_right c0.val D:(Nat.gcd c0.val D:ℤ)∣D).trans hsum
   have h2:(Nat.gcd c0.val D:ℤ)∣(c0.val:ℤ):=by exact_mod_cast Nat.gcd_dvd_left c0.val D
   have h3:((Nat.gcd c0.val D:ℕ):ℤ)∣((-c0).val:ℤ):=by
     have:=dvd_sub h1 h2;simpa using this
   exact Int.natCast_dvd_natCast.mp h3
private lemma card_congSL2_eq_sum_slices (R C_small D:ℕ) (g0:ZMod D × ZMod D × ZMod D × ZMod D) :
   let Spos:=(Ioc C_small R).filter (fun n:ℕ=>(n:ZMod D)=g0.2.2.1)
   let Sneg:=(Ioc C_small R).filter (fun n:ℕ=>(n:ZMod D)=-g0.2.2.1)
   (CongSL2 R C_small D g0).card =(∑ n∈Spos,(SliceC R D g0 (n:ℤ)).card) +(∑ n∈Sneg,(SliceC R D g0 (-(n:ℤ))).card):=by
 classical
 intro Spos Sneg
 let Ppos:=(CongSL2 R C_small D g0).filter (fun acd=>0<acd.2.1)
 let Pneg:=(CongSL2 R C_small D g0).filter (fun acd=>acd.2.1<0)
 have hdisj:Disjoint Ppos Pneg:=by
   rw [disjoint_left]
   intro acd h1 h2
   have:=(mem_filter.mp h1).2
   have:=(mem_filter.mp h2).2
   omega
 have hunion:CongSL2 R C_small D g0=Ppos∪Pneg:=by
   ext acd
   simp only [Ppos,Pneg,Finset.mem_union,mem_filter]
   constructor
   · intro h
     have hc_abs:(C_small:ℤ) < |acd.2.1|:=by
       simp only [CongSL2,AmbientSL2,mem_filter,mem_product] at h;exact h.1.1.2.1.2
     have hc_ne:acd.2.1≠0:=by intro h0;rw [h0,abs_zero] at hc_abs;omega
     rcases lt_or_gt_of_ne hc_ne with hlt | hgt
     · exact Or.inr ⟨h,hlt⟩
     · exact Or.inl ⟨h,hgt⟩
   · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
 rw [hunion,card_union_of_disjoint hdisj]
 have hpos_eq:Ppos.card=∑ n∈Spos,(SliceC R D g0 (n:ℤ)).card:=by
   rw [← card_sigma]
   refine card_bij (fun acd _=>⟨acd.2.1.toNat,(acd.1,acd.2.2)⟩) ?_ ?_ ?_
   · intro acd hacd
     simp only [Ppos,CongSL2,AmbientSL2,mem_filter,mem_product,mem_Icc] at hacd
     obtain ⟨⟨⟨⟨ha,⟨hc_bnd,hc_abs⟩,hd⟩,hcdvd⟩,ha_m,hb_m,hc_m,hd_m⟩,hc_pos⟩:=hacd
     have hn_eq:(acd.2.1.toNat:ℤ)=acd.2.1:=Int.toNat_of_nonneg hc_pos.le
     rw [mem_sigma]
     refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,?_⟩
     · dsimp only
       have:|acd.2.1|=acd.2.1:=abs_of_pos hc_pos
       omega
     · dsimp only;omega
     · dsimp only;rw [← Int.cast_natCast,hn_eq];exact hc_m
     · simp only [SliceC,mem_filter,mem_product,mem_Icc,hn_eq]
       exact ⟨⟨ha,hd⟩,hcdvd,ha_m,hb_m,hd_m⟩
   · intro x1 hx1 x2 hx2 h
     have h1_pos:0<x1.2.1:=(mem_filter.mp hx1).2
     have h2_pos:0<x2.2.1:=(mem_filter.mp hx2).2
     simp only [Sigma.mk.inj_iff,heq_eq_eq] at h
     have hc_eq:x1.2.1=x2.2.1:=by rw [← Int.toNat_of_nonneg h1_pos.le,← Int.toNat_of_nonneg h2_pos.le,h.1]
     have ⟨ha_eq,hd_eq⟩:=Prod.mk.inj h.2
     exact Prod.ext ha_eq (Prod.ext hc_eq hd_eq)
   · intro y hy
     rw [mem_sigma] at hy
     obtain ⟨hn,had⟩:=hy
     simp only [Spos,mem_filter,mem_Ioc] at hn;simp only [SliceC,mem_filter,mem_product,mem_Icc] at had
     refine ⟨(y.2.1,(y.1:ℤ),y.2.2),?_,?_⟩
     · simp only [Ppos,CongSL2,AmbientSL2,mem_filter,mem_product,mem_Icc]
       refine ⟨⟨⟨⟨had.1.1,⟨⟨by omega,by omega⟩,?_⟩,had.1.2⟩,had.2.1⟩,had.2.2.1,had.2.2.2.1,by simpa using hn.2,had.2.2.2.2⟩,by omega⟩
       rw [abs_of_pos (by omega)];omega
     · ext <;> simp
 have hneg_eq:Pneg.card=∑ n∈Sneg,(SliceC R D g0 (-(n:ℤ))).card:=by
   rw [← card_sigma]
   refine card_bij (fun acd _=>⟨(-acd.2.1).toNat,(acd.1,acd.2.2)⟩) ?_ ?_ ?_
   · intro acd hacd
     simp only [Pneg,CongSL2,AmbientSL2,mem_filter,mem_product,mem_Icc] at hacd
     obtain ⟨⟨⟨⟨ha,⟨hc_bnd,hc_abs⟩,hd⟩,hcdvd⟩,ha_m,hb_m,hc_m,hd_m⟩,hc_neg⟩:=hacd
     have hn_eq:((-acd.2.1).toNat:ℤ)=-acd.2.1:=Int.toNat_of_nonneg (by omega)
     have hc_eq:-(((-acd.2.1).toNat:ℤ))=acd.2.1:=by linarith
     rw [mem_sigma]
     refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,?_⟩
     · dsimp only
       have:|acd.2.1|=-acd.2.1:=abs_of_neg hc_neg
       omega
     · dsimp only;omega
     · dsimp only;rw [← Int.cast_natCast,hn_eq,Int.cast_neg,hc_m]
     · simp only [SliceC,mem_filter,mem_product,mem_Icc,hc_eq]
       exact ⟨⟨ha,hd⟩,hcdvd,ha_m,hb_m,hd_m⟩
   · intro x1 hx1 x2 hx2 h
     have h1_neg:x1.2.1<0:=(mem_filter.mp hx1).2
     have h2_neg:x2.2.1<0:=(mem_filter.mp hx2).2
     simp only [Sigma.mk.inj_iff,heq_eq_eq] at h
     have hc_eq:x1.2.1=x2.2.1:=by
       have e1:((-x1.2.1).toNat:ℤ)=-x1.2.1:=Int.toNat_of_nonneg (by omega)
       have e2:((-x2.2.1).toNat:ℤ)=-x2.2.1:=Int.toNat_of_nonneg (by omega)
       omega
     have ⟨ha_eq,hd_eq⟩:=Prod.mk.inj h.2
     exact Prod.ext ha_eq (Prod.ext hc_eq hd_eq)
   · intro y hy
     rw [mem_sigma] at hy
     obtain ⟨hn,had⟩:=hy
     simp only [Sneg,mem_filter,mem_Ioc] at hn;simp only [SliceC,mem_filter,mem_product,mem_Icc] at had
     refine ⟨(y.2.1,-(y.1:ℤ),y.2.2),?_,?_⟩
     · simp only [Pneg,CongSL2,AmbientSL2,mem_filter,mem_product,mem_Icc]
       refine ⟨⟨⟨⟨had.1.1,⟨⟨by omega,by omega⟩,?_⟩,had.1.2⟩,had.2.1⟩,had.2.2.1,had.2.2.2.1,?_,had.2.2.2.2⟩,by omega⟩
       · rw [abs_neg,abs_of_pos (by omega)];omega
       · rw [Int.cast_neg,Int.cast_natCast,hn.2,neg_neg]
     · ext <;> simp
 rw [hpos_eq,hneg_eq]
private lemma sl2_half_slice_err (h_ram:∀ (q:ℕ) [NeZero q] (u:ℤ),‖ramanujan q u‖≤(Int.gcd u q:ℝ)) (C_K:ℝ) (hCK_pos:0<C_K) (h_kloo:∀ (q:ℕ) [NeZero q] (u v:ℤ),‖kloosterman q u v‖≤C_K*((Nat.gcd (Int.gcd u q) (Int.gcd v q):ℝ)^((1:ℝ)/4))*(q:ℝ)^((7:ℝ)/8)) (h_fsum:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖≤2*(q:ℝ)*(log q+1)) (h_fgcd:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,((Nat.gcd u q:ℝ)^((1:ℝ)/4))*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ)) (h_fgcd1:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,(Nat.gcd u q:ℝ)*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ)) (C_div:ℝ) (hCdiv_pos:0<C_div) (h_div:∀ q:ℕ,0<q→(q.divisors.card:ℝ)≤C_div*(q:ℝ)^((1:ℝ)/32)) (R C_small D:ℕ) (hC:1≤C_small) (hCR:C_small≤R) (hD:Squarefree D) (hDR:D≤R) (g0:ZMod D × ZMod D × ZMod D × ZMod D) (hg0:g0.1*g0.2.2.2-g0.2.1*g0.2.2.1=1) (s:ℤ) (hs:s=1∨s=-1) :
   let S:=(Ioc C_small R).filter (fun n:ℕ=>(n:ZMod D)=(s:ZMod D)*g0.2.2.1)
   let D1:ℕ:=Nat.gcd g0.2.2.1.val D
   |∑ n∈S,((SliceC R D g0 (s*(n:ℤ))).card:ℝ) - ∑ n∈S,(4*(R:ℝ)^2/(D:ℝ)^2)*((totient n:ℝ)/(n:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))| ≤ (1000000*C_div+1000000*C_K*C_div+10000) *(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by
 classical
 intro S D1
 have hD_pos:1≤D:=Nat.pos_of_ne_zero hD.ne_zero
 have:NeZero D:=⟨hD.ne_zero⟩
 have hR1:1≤R:=hC.trans hCR
 have hR_pos:(0:ℝ)<(R:ℝ):=by positivity
 have hC_pos:(0:ℝ)<(C_small:ℝ):=by positivity
 have hD_posR:(0:ℝ)<(D:ℝ):=by positivity
 have hR1R:(1:ℝ)≤(R:ℝ):=by exact_mod_cast hR1
 have hD1R:(1:ℝ)≤(D:ℝ):=by exact_mod_cast hD_pos
 have hL1:(1:ℝ)≤(R:ℝ)/(C_small:ℝ):=by rw [one_le_div hC_pos];exact_mod_cast hCR
 have hD_pow1:(1:ℝ)≤(D:ℝ)^((1:ℝ)/8):=one_le_rpow hD1R (by norm_num)
 have hDR_real:(D:ℝ)≤(R:ℝ):=by exact_mod_cast hDR
 have hD1D:D1∣D:=Nat.gcd_dvd_right _ _
 have hD1_le_D:(D1:ℝ)≤(D:ℝ):=by exact_mod_cast Nat.le_of_dvd hD_pos hD1D
 let mainN:ℕ→ℝ:=fun n =>
   (4*(R:ℝ)^2/(D:ℝ)^2)*((totient n:ℝ)/(n:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))
 have hlogR:log (R:ℝ)+1≤200*(R:ℝ)^((1:ℝ)/128):=log_add_one_le_rpow R hR1
 have hlogR_nn:0≤log (R:ℝ)+1:=by linarith [log_nonneg hR1R]
 have hScard:(S.card:ℝ)≤2*(R:ℝ)/(D:ℝ):=by
   have h1:S.card≤R/D+1:=card_Ioc_cong_le C_small R D hD_pos _
   have h2:((R/D:ℕ):ℝ)≤(R:ℝ)/(D:ℝ):=by rw [le_div_iff₀ hD_posR];exact_mod_cast Nat.div_mul_le_self R D
   have h3:(1:ℝ)≤(R:ℝ)/(D:ℝ):=by rw [one_le_div hD_posR];exact hDR_real
   have h1R:(S.card:ℝ)≤((R/D:ℕ):ℝ)+1:=by exact_mod_cast h1
   have h2R:2*(R:ℝ)/(D:ℝ)=(R:ℝ)/(D:ℝ)+(R:ℝ)/(D:ℝ):=by ring
   linarith
 have hsum_inv_S:∑ n∈S,(1:ℝ)/(n:ℝ)≤log (R:ℝ)+1:=by
   calc ∑ n∈S,(1:ℝ)/(n:ℝ)
       ≤ ∑ n∈Icc 1 R,(1:ℝ)/(n:ℝ):=by
         apply sum_le_sum_of_subset_of_nonneg
         · intro n hn
           have hm:=mem_Ioc.mp (mem_filter.mp hn).1
           exact mem_Icc.mpr ⟨by omega,hm.2⟩
         · intro _ _ _;positivity
     _≤log (R:ℝ)+1:=harmonic_le_log_add_one R hR1
 rw [← sum_sub_distrib]
 have hterm_err:∀ n∈S,
     |((SliceC R D g0 (s*(n:ℤ))).card:ℝ)-mainN n| ≤ 16*(R:ℝ)*(1/(n:ℝ)) +16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)*(1/(n:ℝ)) +4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((29:ℝ)/32)*(log (R:ℝ)+1)^2:=by
   intro n hn
   have hn_mem:=mem_Ioc.mp (mem_filter.mp hn).1
   have hn_mod:(n:ZMod D)=(s:ZMod D)*g0.2.2.1:=(mem_filter.mp hn).2
   have hn_pos:0<n:=by omega
   have hn_le:(n:ℝ)≤(R:ℝ):=by exact_mod_cast hn_mem.2
   have hsn_ne:s*(n:ℤ)≠0:=by rcases hs with rfl | rfl <;> omega
   have hsn_abs:(s*(n:ℤ)).natAbs=n:=by rcases hs with rfl | rfl <;> simp
   have hsn_mod:((s*(n:ℤ):ℤ):ZMod D)=g0.2.2.1:=by
     rw [Int.cast_mul,Int.cast_natCast,hn_mod,← mul_assoc]
     rcases hs with rfl | rfl <;> simp
   have hfc:=fixed_c_count_bound h_ram C_K hCK_pos h_kloo h_fsum h_fgcd h_fgcd1 R D hR1 hD g0 hg0
     (s*(n:ℤ)) hsn_ne hsn_mod
   dsimp only at hfc;rw [hsn_abs] at hfc
   have hlog_n:log (n:ℝ)+1≤log (R:ℝ)+1:=by linarith [log_le_log (by positivity:(0:ℝ)<(n:ℝ)) hn_le]
   have hlog_n_nn:0≤log (n:ℝ)+1:=by
     have:(1:ℝ)≤(n:ℝ):=by exact_mod_cast hn_pos
     linarith [log_nonneg this]
   have hdiv_n:(n.divisors.card:ℝ)≤C_div*(R:ℝ)^((1:ℝ)/32):=by
     calc (n.divisors.card:ℝ)≤C_div*(n:ℝ)^((1:ℝ)/32):=h_div n hn_pos
       _≤C_div*(R:ℝ)^((1:ℝ)/32) :=mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hn_le (by norm_num)) hCdiv_pos.le
   have hRD1:(12*(R:ℝ)/(D:ℝ)+4)*(D1:ℝ)≤16*(R:ℝ):=by
     have h1:12*(R:ℝ)/(D:ℝ)+4≤16*(R:ℝ)/(D:ℝ):=by
       have:(4:ℝ)≤4*(R:ℝ)/(D:ℝ):=by rw [le_div_iff₀ hD_posR];linarith
       have heq:16*(R:ℝ)/(D:ℝ)=12*(R:ℝ)/(D:ℝ)+4*(R:ℝ)/(D:ℝ):=by ring
       linarith
     calc (12*(R:ℝ)/(D:ℝ)+4)*(D1:ℝ)
         ≤ (16*(R:ℝ)/(D:ℝ))*(D:ℝ):=mul_le_mul h1 hD1_le_D (by positivity) (by positivity)
       _=16*(R:ℝ):=by field_simp
   have hRD2:(8*(R:ℝ)/(D:ℝ)+8)*(D1:ℝ)≤16*(R:ℝ):=by
     have h1:8*(R:ℝ)/(D:ℝ)+8≤16*(R:ℝ)/(D:ℝ):=by
       have:(8:ℝ)≤8*(R:ℝ)/(D:ℝ):=by rw [le_div_iff₀ hD_posR];linarith
       have heq:16*(R:ℝ)/(D:ℝ)=8*(R:ℝ)/(D:ℝ)+8*(R:ℝ)/(D:ℝ):=by ring
       linarith
     calc (8*(R:ℝ)/(D:ℝ)+8)*(D1:ℝ)
         ≤ (16*(R:ℝ)/(D:ℝ))*(D:ℝ):=mul_le_mul h1 hD1_le_D (by positivity) (by positivity)
       _=16*(R:ℝ):=by field_simp
   have ht1:(12*(R:ℝ)/(D:ℝ)+4)*(D1:ℝ)/(n:ℝ)≤16*(R:ℝ)*(1/(n:ℝ)):=by rw [mul_one_div];exact div_le_div_of_nonneg_right hRD1 (by positivity)
   have ht2:(8*(R:ℝ)/(D:ℝ)+8)*(D1:ℝ)*(log (n:ℝ)+1)*(n.divisors.card:ℝ)/(n:ℝ) ≤ 16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)*(1/(n:ℝ)):=by
     have hnum:(8*(R:ℝ)/(D:ℝ)+8)*(D1:ℝ)*(log (n:ℝ)+1)*(n.divisors.card:ℝ) ≤ 16*(R:ℝ)*(log (R:ℝ)+1)*(C_div*(R:ℝ)^((1:ℝ)/32)):=by
       have ha:=mul_le_mul hRD2 hlog_n hlog_n_nn (by positivity)
       exact mul_le_mul ha hdiv_n (Nat.cast_nonneg _) (by positivity)
     have hnum':16*(R:ℝ)*(log (R:ℝ)+1)*(C_div*(R:ℝ)^((1:ℝ)/32)) =16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1):=by ring
     rw [← hnum',mul_one_div]
     exact div_le_div_of_nonneg_right hnum (by positivity)
   have ht3:4*C_K*(D1:ℝ)^((9:ℝ)/8)*(n:ℝ)^((7:ℝ)/8)*(log (n:ℝ)+1)^2*(n.divisors.card:ℝ) ≤ 4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((29:ℝ)/32)*(log (R:ℝ)+1)^2:=by
     have hD1p:(D1:ℝ)^((9:ℝ)/8)≤(D:ℝ)^((9:ℝ)/8) :=rpow_le_rpow (by positivity) hD1_le_D (by norm_num)
     have hnp:(n:ℝ)^((7:ℝ)/8)≤(R:ℝ)^((7:ℝ)/8) :=rpow_le_rpow (by positivity) hn_le (by norm_num)
     have hlog2:(log (n:ℝ)+1)^2≤(log (R:ℝ)+1)^2:=by nlinarith
     have hRpow:(R:ℝ)^((7:ℝ)/8)*(R:ℝ)^((1:ℝ)/32)=(R:ℝ)^((29:ℝ)/32):=by rw [← rpow_add hR_pos];norm_num
     calc 4*C_K*(D1:ℝ)^((9:ℝ)/8)*(n:ℝ)^((7:ℝ)/8)*(log (n:ℝ)+1)^2*(n.divisors.card:ℝ)
         ≤ 4*C_K*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((7:ℝ)/8)*(log (R:ℝ)+1)^2 *(C_div*(R:ℝ)^((1:ℝ)/32)):=by
           have h1:=mul_le_mul_of_nonneg_left hD1p (by positivity:0≤4*C_K)
           have h2:=mul_le_mul h1 hnp (by positivity) (by positivity)
           have h3:=mul_le_mul h2 hlog2 (by positivity) (by positivity)
           exact mul_le_mul h3 hdiv_n (Nat.cast_nonneg _) (by positivity)
       _=4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*((R:ℝ)^((7:ℝ)/8)*(R:ℝ)^((1:ℝ)/32)) *(log (R:ℝ)+1)^2:=by ring
       _=4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((29:ℝ)/32)*(log (R:ℝ)+1)^2:=by rw [hRpow]
   exact hfc.trans (by linarith)
 have hRp_comb:∀ a b:ℝ,1+a+b≤31/16 → (R:ℝ)*(R:ℝ)^a*(R:ℝ)^b≤(R:ℝ)^((31:ℝ)/16):=by
   intro a b hab
   have h1:(R:ℝ)*(R:ℝ)^a*(R:ℝ)^b=(R:ℝ)^(1+(a+b)):=by rw [rpow_add hR_pos,rpow_one,rpow_add hR_pos];ring
   rw [h1]
   exact rpow_le_rpow_of_exponent_le hR1R (by linarith)
 have hRp1:(R:ℝ)*(R:ℝ)^((1:ℝ)/128)≤(R:ℝ)^((31:ℝ)/16):=by
   have h1:=hRp_comb ((1:ℝ)/128) 0 (by norm_num)
   simpa [rpow_zero] using h1
 have hRp2:(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(R:ℝ)^((1:ℝ)/64)≤(R:ℝ)^((31:ℝ)/16) :=hRp_comb _ _ (by norm_num)
 have hRp3:(R:ℝ)*(R:ℝ)^((29:ℝ)/32)*(R:ℝ)^((1:ℝ)/64)≤(R:ℝ)^((31:ℝ)/16) :=hRp_comb _ _ (by norm_num)
 have hDp:(D:ℝ)^((9:ℝ)/8)/(D:ℝ)=(D:ℝ)^((1:ℝ)/8):=by
   rw [div_eq_iff hD_posR.ne']
   have h1:(D:ℝ)^((1:ℝ)/8)*(D:ℝ)=(D:ℝ)^((1:ℝ)/8+1):=by rw [rpow_add hD_posR,rpow_one]
   rw [h1];norm_num
 have hlog2_le:(log (R:ℝ)+1)^2≤40000*(R:ℝ)^((1:ℝ)/64):=by
   have hsq:(log (R:ℝ)+1)^2≤(200*(R:ℝ)^((1:ℝ)/128))^2:=by nlinarith only [hlogR,hlogR_nn]
   have hrp:((R:ℝ)^((1:ℝ)/128))^2=(R:ℝ)^((1:ℝ)/64):=by rw [sq,← rpow_add hR_pos];norm_num
   nlinarith only [hsq,hrp]
 have hDL:(1:ℝ)≤(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by nlinarith only [hD_pow1,hL1]
 have hA:16*(R:ℝ)*(log (R:ℝ)+1) ≤ 10000*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by
   have h1:16*(R:ℝ)*(log (R:ℝ)+1)≤3200*((R:ℝ)*(R:ℝ)^((1:ℝ)/128)):=by nlinarith only [hlogR,hR_pos]
   have h2:3200*((R:ℝ)*(R:ℝ)^((1:ℝ)/128))≤10000*(R:ℝ)^((31:ℝ)/16):=by
     have hnn:0≤(R:ℝ)^((31:ℝ)/16):=by positivity
     linarith only [hRp1,hnn]
   have h3:10000*(R:ℝ)^((31:ℝ)/16)*1 ≤ 10000*(R:ℝ)^((31:ℝ)/16)*((D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ))) :=mul_le_mul_of_nonneg_left hDL (by positivity)
   have h3':10000*(R:ℝ)^((31:ℝ)/16)*((D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ))) =10000*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by ring
   linarith only [h1,h2,h3,h3']
 have hB:16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)^2 ≤ 1000000*C_div*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by
   have h1:16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)^2 ≤ 640000*C_div*((R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(R:ℝ)^((1:ℝ)/64)):=by
     have hm:=mul_le_mul_of_nonneg_left hlog2_le (by positivity:0≤16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32))
     have heq:16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(40000*(R:ℝ)^((1:ℝ)/64)) =640000*C_div*((R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(R:ℝ)^((1:ℝ)/64)):=by ring
     linarith only [hm,heq]
   have h2:640000*C_div*((R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(R:ℝ)^((1:ℝ)/64)) ≤ 1000000*C_div*(R:ℝ)^((31:ℝ)/16):=by
     have hm:=mul_le_mul_of_nonneg_left hRp2 (by positivity:0≤640000*C_div)
     have hnn:0≤C_div*(R:ℝ)^((31:ℝ)/16):=by positivity
     linarith only [hm,hnn]
   have h3:1000000*C_div*(R:ℝ)^((31:ℝ)/16)*1 ≤ 1000000*C_div*(R:ℝ)^((31:ℝ)/16)*((D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ))) :=mul_le_mul_of_nonneg_left hDL (by positivity)
   have h3':1000000*C_div*(R:ℝ)^((31:ℝ)/16)*((D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ))) =1000000*C_div*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by ring
   linarith only [h1,h2,h3,h3']
 have hC':(2*(R:ℝ)/(D:ℝ)) *(4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((29:ℝ)/32)*(log (R:ℝ)+1)^2) ≤ 1000000*C_K*C_div*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by
   have hrew:(2*(R:ℝ)/(D:ℝ)) *(4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((29:ℝ)/32)*(log (R:ℝ)+1)^2) =8*C_K*C_div*((D:ℝ)^((9:ℝ)/8)/(D:ℝ))*((R:ℝ)*(R:ℝ)^((29:ℝ)/32)) *(log (R:ℝ)+1)^2:=by ring
   rw [hrew,hDp]
   have h1:8*C_K*C_div*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)*(R:ℝ)^((29:ℝ)/32)) *(log (R:ℝ)+1)^2 ≤ 320000*C_K*C_div*(D:ℝ)^((1:ℝ)/8) *((R:ℝ)*(R:ℝ)^((29:ℝ)/32)*(R:ℝ)^((1:ℝ)/64)):=by
     have hm:=mul_le_mul_of_nonneg_left hlog2_le
       (by positivity:0≤8*C_K*C_div*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)*(R:ℝ)^((29:ℝ)/32)))
     have heq:8*C_K*C_div*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)*(R:ℝ)^((29:ℝ)/32)) *(40000*(R:ℝ)^((1:ℝ)/64)) =320000*C_K*C_div*(D:ℝ)^((1:ℝ)/8) *((R:ℝ)*(R:ℝ)^((29:ℝ)/32)*(R:ℝ)^((1:ℝ)/64)):=by ring
     linarith only [hm,heq]
   have h2:320000*C_K*C_div*(D:ℝ)^((1:ℝ)/8) *((R:ℝ)*(R:ℝ)^((29:ℝ)/32)*(R:ℝ)^((1:ℝ)/64)) ≤ 1000000*C_K*C_div*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8):=by
     have hm:=mul_le_mul_of_nonneg_left hRp3 (by positivity:0≤320000*C_K*C_div*(D:ℝ)^((1:ℝ)/8))
     have hnn:0≤C_K*C_div*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8):=by positivity
     have heq:320000*C_K*C_div*(D:ℝ)^((1:ℝ)/8)*(R:ℝ)^((31:ℝ)/16) =320000*(C_K*C_div*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)):=by ring
     linarith only [hm,hnn,heq]
   have h3:1000000*C_K*C_div*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*1 ≤ 1000000*C_K*C_div*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)) :=mul_le_mul_of_nonneg_left hL1 (by positivity)
   linarith only [h1,h2,h3]
 have hsum_rhs:(1000000*C_div+1000000*C_K*C_div+10000) *(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)) =10000*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)) +1000000*C_div*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)) +1000000*C_K*C_div*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by ring
 calc |∑ n∈S,(((SliceC R D g0 (s*(n:ℤ))).card:ℝ)-mainN n)|
     ≤ ∑ n∈S,|((SliceC R D g0 (s*(n:ℤ))).card:ℝ)-mainN n|:=abs_sum_le_sum_abs _ _
   _≤∑ n∈S,(16*(R:ℝ)*(1/(n:ℝ)) +16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)*(1/(n:ℝ)) +4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((29:ℝ)/32)*(log (R:ℝ)+1)^2) :=sum_le_sum hterm_err
   _=16*(R:ℝ)*(∑ n∈S,(1:ℝ)/(n:ℝ)) +16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)*(∑ n∈S,(1:ℝ)/(n:ℝ)) +(S.card:ℝ)*(4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((29:ℝ)/32)*(log (R:ℝ)+1)^2):=by rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul]
   _≤16*(R:ℝ)*(log (R:ℝ)+1) +16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)^2 +(2*(R:ℝ)/(D:ℝ))*(4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((29:ℝ)/32)*(log (R:ℝ)+1)^2):=by
       have ha:16*(R:ℝ)*(∑ n∈S,(1:ℝ)/(n:ℝ))≤16*(R:ℝ)*(log (R:ℝ)+1) :=mul_le_mul_of_nonneg_left hsum_inv_S (by positivity)
       have hb:16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)*(∑ n∈S,(1:ℝ)/(n:ℝ)) ≤ 16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)^2:=by
         have hm:=mul_le_mul_of_nonneg_left hsum_inv_S
           (by positivity:0≤16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1))
         have hsq:16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)*(log (R:ℝ)+1) =16*C_div*(R:ℝ)*(R:ℝ)^((1:ℝ)/32)*(log (R:ℝ)+1)^2:=by ring
         linarith only [hm,hsq]
       have hc:(S.card:ℝ)*(4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((29:ℝ)/32)*(log (R:ℝ)+1)^2) ≤ (2*(R:ℝ)/(D:ℝ))*(4*C_K*C_div*(D:ℝ)^((9:ℝ)/8)*(R:ℝ)^((29:ℝ)/32)*(log (R:ℝ)+1)^2) :=mul_le_mul_of_nonneg_right hScard (by positivity)
       linarith only [ha,hb,hc]
   _≤(1000000*C_div+1000000*C_K*C_div+10000) *(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by linarith only [hA,hB,hC',hsum_rhs]
private lemma sl2_half_sum_bound (h_ram:∀ (q:ℕ) [NeZero q] (u:ℤ),‖ramanujan q u‖≤(Int.gcd u q:ℝ)) (C_K:ℝ) (hCK_pos:0<C_K) (h_kloo:∀ (q:ℕ) [NeZero q] (u v:ℤ),‖kloosterman q u v‖≤C_K*((Nat.gcd (Int.gcd u q) (Int.gcd v q):ℝ)^((1:ℝ)/4))*(q:ℝ)^((7:ℝ)/8)) (h_fsum:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖≤2*(q:ℝ)*(log q+1)) (h_fgcd:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,((Nat.gcd u q:ℝ)^((1:ℝ)/4))*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ)) (h_fgcd1:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,(Nat.gcd u q:ℝ)*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ)) (C_div:ℝ) (hCdiv_pos:0<C_div) (h_div:∀ q:ℕ,0<q→(q.divisors.card:ℝ)≤C_div*(q:ℝ)^((1:ℝ)/32)) (R C_small D:ℕ) (hC:1≤C_small) (hCR:C_small≤R) (hD:Squarefree D) (hDR:D≤R) (g0:ZMod D × ZMod D × ZMod D × ZMod D) (hg0:g0.1*g0.2.2.2-g0.2.1*g0.2.2.1=1) (s:ℤ) (hs:s=1∨s=-1) :
   let S:=(Ioc C_small R).filter (fun n:ℕ=>(n:ZMod D)=(s:ZMod D)*g0.2.2.1)
   |∑ n∈S,((SliceC R D g0 (s*(n:ℤ))).card:ℝ) - (4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))| ≤ (1000000*C_div+1000000*C_K*C_div+20000) *(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by
 classical
 intro S
 have hD_pos:1≤D:=Nat.pos_of_ne_zero hD.ne_zero
 have:NeZero D:=⟨hD.ne_zero⟩
 have hR1:1≤R:=hC.trans hCR
 have hR_pos:(0:ℝ)<(R:ℝ):=by positivity
 have hC_pos:(0:ℝ)<(C_small:ℝ):=by positivity
 have hD_posR:(0:ℝ)<(D:ℝ):=by positivity
 have hR1R:(1:ℝ)≤(R:ℝ):=by exact_mod_cast hR1
 have hD1R:(1:ℝ)≤(D:ℝ):=by exact_mod_cast hD_pos
 have hL1:(1:ℝ)≤(R:ℝ)/(C_small:ℝ):=by rw [one_le_div hC_pos];exact_mod_cast hCR
 have hD_pow1:(1:ℝ)≤(D:ℝ)^((1:ℝ)/8):=one_le_rpow hD1R (by norm_num)
 set D1:ℕ:=Nat.gcd g0.2.2.1.val D
 have hD1D:D1∣D:=Nat.gcd_dvd_right _ _
 have hD1_pos:0<D1:=Nat.pos_of_dvd_of_pos hD1D hD_pos
 have hD1_le_D:(D1:ℝ)≤(D:ℝ):=by exact_mod_cast Nat.le_of_dvd hD_pos hD1D
 have hD1_gcd_s:Nat.gcd ((s:ZMod D)*g0.2.2.1).val D=D1:=by
   rcases hs with rfl | rfl
   · simp [D1]
   · simp only [Int.cast_neg,Int.cast_one,neg_one_mul]
     exact gcd_neg_zmod_val D g0.2.2.1
 have htot1_pos:(0:ℝ)<(totient D1:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hD1_pos
 have htot1_ge1:(1:ℝ)≤(totient D1:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hD1_pos
 let mainN:ℕ→ℝ:=fun n =>
   (4*(R:ℝ)^2/(D:ℝ)^2)*((totient n:ℝ)/(n:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))
 have hlogR:log (R:ℝ)+1≤200*(R:ℝ)^((1:ℝ)/128):=log_add_one_le_rpow R hR1
 have hlogR_nn:0≤log (R:ℝ)+1:=by linarith [log_nonneg hR1R]
 have hsum_slice_err:=sl2_half_slice_err h_ram C_K hCK_pos h_kloo h_fsum h_fgcd h_fgcd1 C_div hCdiv_pos h_div
   R C_small D hC hCR hD hDR g0 hg0 s hs
 dsimp only at hsum_slice_err
 have hmain_err:|∑ n∈S,mainN n - (4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))| ≤ 10000*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by
   have hsum_ap:=sum_totient_div_sq_ap C_small R D hC hCR hD ((s:ZMod D)*g0.2.2.1)
   dsimp only at hsum_ap;rw [hD1_gcd_s] at hsum_ap
   set Kcoef:ℝ:=(4*(R:ℝ)^2/(D:ℝ)^2)*((D1:ℝ)/(totient D1:ℝ))
   have hKcoef_nn:0≤Kcoef:=by positivity
   have hsum_factor:∑ n∈S,mainN n=Kcoef*∑ n∈S,(totient n:ℝ)/((n:ℝ)^2):=by
     rw [mul_sum]
     refine sum_congr rfl fun n _=>?_
     dsimp only [mainN,Kcoef];ring
   have hmain_factor:(4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1))) =Kcoef*(((totient D1:ℝ)/(D1:ℝ))*(1/(D:ℝ)) *(∏ r∈D.primeFactors,(1-1/(r:ℝ)^2)⁻¹)*cMoebius *log ((R:ℝ)/(C_small:ℝ))):=by
     have heul:=sl2_euler_prod_eq D hD
     have hD1_ne:(D1:ℝ)≠0:=by positivity
     have htot_ne:(totient D1:ℝ)≠0:=htot1_pos.ne'
     have hD_ne:(D:ℝ)≠0:=hD_posR.ne'
     have hcancel:((D1:ℝ)/(totient D1:ℝ))*((totient D1:ℝ)/(D1:ℝ))=1:=by field_simp
     dsimp only [Kcoef]
     calc (4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /
           (∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))
         = 4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ)) *(1/(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))):=by ring
       _=4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ)) *((1/(D:ℝ)^2)*(1/(D:ℝ))*(∏ r∈D.primeFactors,(1-1/(r:ℝ)^2)⁻¹)):=by rw [← heul]
       _=(4*(R:ℝ)^2/(D:ℝ)^2)*(((D1:ℝ)/(totient D1:ℝ))*((totient D1:ℝ)/(D1:ℝ))) *(1/(D:ℝ))*(∏ r∈D.primeFactors,(1-1/(r:ℝ)^2)⁻¹)*cMoebius *log ((R:ℝ)/(C_small:ℝ)):=by rw [hcancel];ring
       _=_:=by ring
   have hKcoef_le:Kcoef≤4*(R:ℝ)^2:=by
     have h1:(D1:ℝ)/(totient D1:ℝ)≤(D:ℝ):=by
       calc (D1:ℝ)/(totient D1:ℝ)≤(D1:ℝ):=div_le_self (by positivity) htot1_ge1
         _≤(D:ℝ):=hD1_le_D
     have h2:(D:ℝ)/(D:ℝ)^2≤1:=by rw [div_le_one (sq_pos_of_pos hD_posR)];nlinarith
     calc Kcoef=4*(R:ℝ)^2*(((D1:ℝ)/(totient D1:ℝ))/(D:ℝ)^2):=by
           dsimp only [Kcoef];ring
       _≤4*(R:ℝ)^2*((D:ℝ)/(D:ℝ)^2):=by apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) (by positivity)
       _≤4*(R:ℝ)^2*1:=mul_le_mul_of_nonneg_left h2 (by positivity)
       _=4*(R:ℝ)^2:=mul_one _
   have hlog_ratio_le:log ((R:ℝ)/(C_small:ℝ))≤log (R:ℝ)+1:=by
     have h1:(R:ℝ)/(C_small:ℝ)≤(R:ℝ):=div_le_self hR_pos.le (by exact_mod_cast hC)
     linarith [log_le_log (by positivity) h1]
   have hRp1:(R:ℝ)*(R:ℝ)^((1:ℝ)/128)≤(R:ℝ)^((31:ℝ)/16):=by
     have h1:(R:ℝ)*(R:ℝ)^((1:ℝ)/128)=(R:ℝ)^(1+(1:ℝ)/128):=by rw [rpow_add hR_pos,rpow_one]
     rw [h1]
     exact rpow_le_rpow_of_exponent_le hR1R (by norm_num)
   rw [hsum_factor,hmain_factor,← mul_sub,abs_mul,abs_of_nonneg hKcoef_nn]
   calc Kcoef*|∑ n∈S,(totient n:ℝ)/(n:ℝ)^2-_|
       ≤ (4*(R:ℝ)^2)*((log (R:ℝ)+1)/(C_small:ℝ) +2*log ((R:ℝ)/(C_small:ℝ))/(R:ℝ)) :=mul_le_mul hKcoef_le hsum_ap (abs_nonneg _) (by positivity)
     _≤(4*(R:ℝ)^2)*((log (R:ℝ)+1)/(C_small:ℝ) +2*(log (R:ℝ)+1)/(R:ℝ)):=by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         have:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_ratio_le (by norm_num:(0:ℝ)≤2)) hR_pos.le
         linarith
     _=4*(R:ℝ)*(log (R:ℝ)+1)*((R:ℝ)/(C_small:ℝ))+8*(R:ℝ)*(log (R:ℝ)+1):=by field_simp;ring
     _≤12*(R:ℝ)*(log (R:ℝ)+1)*((R:ℝ)/(C_small:ℝ)):=by
         have:8*(R:ℝ)*(log (R:ℝ)+1)*1 ≤ 8*(R:ℝ)*(log (R:ℝ)+1)*((R:ℝ)/(C_small:ℝ)) :=mul_le_mul_of_nonneg_left hL1 (by positivity)
         linarith
     _≤10000*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by
         have h1:12*(R:ℝ)*(log (R:ℝ)+1)≤2400*((R:ℝ)*(R:ℝ)^((1:ℝ)/128)):=by nlinarith
         have h2:2400*((R:ℝ)*(R:ℝ)^((1:ℝ)/128))≤10000*(R:ℝ)^((31:ℝ)/16):=by nlinarith
         have h3:10000*(R:ℝ)^((31:ℝ)/16)*1≤10000*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8) :=mul_le_mul_of_nonneg_left hD_pow1 (by positivity)
         have h4:12*(R:ℝ)*(log (R:ℝ)+1)≤10000*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8):=by linarith
         exact mul_le_mul_of_nonneg_right h4 (by positivity)
 have htri:|∑ n∈S,((SliceC R D g0 (s*(n:ℤ))).card:ℝ) - (4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))| ≤
     |∑ n∈S,((SliceC R D g0 (s*(n:ℤ))).card:ℝ) - ∑ n∈S,mainN n| +
     |∑ n∈S,mainN n - (4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))|:=by
   have h1:=abs_add_le
     (∑ n∈S,((SliceC R D g0 (s*(n:ℤ))).card:ℝ) - ∑ n∈S,mainN n)
     (∑ n∈S,mainN n - (4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1))))
   have heq:(∑ n∈S,((SliceC R D g0 (s*(n:ℤ))).card:ℝ) - (4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))) =(∑ n∈S,((SliceC R D g0 (s*(n:ℤ))).card:ℝ) - ∑ n∈S,mainN n) +(∑ n∈S,mainN n - (4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))):=by ring
   rw [heq];exact h1
 have hsum_rhs:(1000000*C_div+1000000*C_K*C_div+20000) *(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)) =(1000000*C_div+1000000*C_K*C_div+10000) *(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)) +10000*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by ring
 linarith
theorem sl2_congruence_count (h_ram:∀ (q:ℕ) [NeZero q] (u:ℤ),‖ramanujan q u‖≤(Int.gcd u q:ℝ)) (C_K:ℝ) (hCK_pos:0<C_K) (h_kloo:∀ (q:ℕ) [NeZero q] (u v:ℤ),‖kloosterman q u v‖≤C_K*((Nat.gcd (Int.gcd u q) (Int.gcd v q):ℝ)^((1:ℝ)/4))*(q:ℝ)^((7:ℝ)/8)) (h_fsum:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖≤2*(q:ℝ)*(log q+1)) (h_fgcd:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,((Nat.gcd u q:ℝ)^((1:ℝ)/4))*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ)) (h_fgcd1:∀ (q:ℕ),0<q→∀ (a b:ℤ),b-a+1≤q → ∑ u∈Ico 1 q,(Nat.gcd u q:ℝ)*‖∑ x∈Icc a b,eUnit q ((u:ℤ)*x)‖ ≤ 2*(q:ℝ)*(log q+1)*(q.divisors.card:ℝ)) (C_div:ℝ) (hCdiv_pos:0<C_div) (h_div:∀ q:ℕ,0<q→(q.divisors.card:ℝ)≤C_div*(q:ℝ)^((1:ℝ)/32)) : ∃ C_err:ℝ,0<C_err ∧∀ (R C_small D:ℕ),1≤C_small→C_small≤R→Squarefree D→D≤R → ∀ g0:ZMod D × ZMod D × ZMod D × ZMod D,g0.1*g0.2.2.2-g0.2.1*g0.2.2.1=1 →
         |((CongSL2 R C_small D g0).card:ℝ) - (8*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))| ≤
         C_err*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)):=by
 refine ⟨2*(1000000*C_div+1000000*C_K*C_div+20000),by positivity,?_⟩
 intro R C_small D hC hCR hD hDR g0 hg0
 have hpos:=sl2_half_sum_bound h_ram C_K hCK_pos h_kloo h_fsum h_fgcd h_fgcd1 C_div hCdiv_pos h_div
   R C_small D hC hCR hD hDR g0 hg0 1 (Or.inl rfl)
 have hneg:=sl2_half_sum_bound h_ram C_K hCK_pos h_kloo h_fsum h_fgcd h_fgcd1 C_div hCdiv_pos h_div
   R C_small D hC hCR hD hDR g0 hg0 (-1) (Or.inr rfl)
 dsimp only at hpos hneg;simp only [Int.cast_one,one_mul,Int.cast_neg,neg_one_mul] at hpos hneg
 have hcard:=card_congSL2_eq_sum_slices R C_small D g0
 dsimp only at hcard
 have hcardR:((CongSL2 R C_small D g0).card:ℝ) =(∑ n∈(Ioc C_small R).filter (fun n:ℕ=>(n:ZMod D)=g0.2.2.1),((SliceC R D g0 (n:ℤ)).card:ℝ)) +(∑ n∈(Ioc C_small R).filter (fun n:ℕ=>(n:ZMod D)=-g0.2.2.1),((SliceC R D g0 (-(n:ℤ))).card:ℝ)):=by rw [hcard];push_cast;rfl
 rw [hcardR]
 have hsplit:(∑ n∈(Ioc C_small R).filter (fun n:ℕ=>(n:ZMod D)=g0.2.2.1),((SliceC R D g0 (n:ℤ)).card:ℝ)) +(∑ n∈(Ioc C_small R).filter (fun n:ℕ=>(n:ZMod D)=-g0.2.2.1),((SliceC R D g0 (-(n:ℤ))).card:ℝ)) - (8*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1))) =((∑ n∈(Ioc C_small R).filter (fun n:ℕ=>(n:ZMod D)=g0.2.2.1),((SliceC R D g0 (n:ℤ)).card:ℝ)) - (4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))) +((∑ n∈(Ioc C_small R).filter (fun n:ℕ=>(n:ZMod D)=-g0.2.2.1),((SliceC R D g0 (-(n:ℤ))).card:ℝ)) - (4*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))):=by ring
 rw [hsplit]
 exact (abs_add_le _ _).trans (by linarith)
end SL2CountHelper
open scoped BigOperators
open Finset
namespace H2Assembly
private lemma sum_divisors_prod_primeFactors (f:ℕ→ℝ) (d:ℕ) (hd:Squarefree d) : ∑ t∈d.divisors,(∏ r∈t.primeFactors,f r)=∏ r∈d.primeFactors,(1+f r):=by
 induction d using Nat.strongRecOn with
 | ind n ih =>
   by_cases hn0:n=0
   · subst hn0;exact absurd hd (by simp)
   by_cases hn1:n=1
   · subst hn1;simp
   let p:=n.minFac
   have hp:p.Prime:=Nat.minFac_prime hn1
   have hpn:p∣n:=Nat.minFac_dvd n
   let m:=n/p
   have hm_eq:n=p*m:=(Nat.mul_div_cancel' hpn).symm
   have hm_lt:m<n:=Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
   have hm_sf:Squarefree m:=hd.squarefree_of_dvd (hm_eq ▸ dvd_mul_left m p)
   have hpm:¬ p∣m:=by
     intro hdiv;exact hp.not_isUnit (hd p (hm_eq ▸ mul_dvd_mul_left p hdiv))
   have hcop_pm:Nat.Coprime p m:=hp.coprime_iff_not_dvd.mpr hpm
   have hpf:n.primeFactors=insert p m.primeFactors:=by
     rw [hm_eq,Nat.primeFactors_mul hp.ne_zero hm_sf.ne_zero,hp.primeFactors]
     ext x;simp
   have hp_not_mem:p∉m.primeFactors:=by rw [Nat.mem_primeFactors];intro ⟨_,h1,_⟩;exact hpm h1
   have hdiv_eq:n.divisors=m.divisors∪m.divisors.image (p*·):=by
     ext t
     simp only [Nat.mem_divisors,Finset.mem_union,Finset.mem_image]
     constructor
     · rintro ⟨htn,_⟩
       rw [hm_eq] at htn
       by_cases hpt:p∣t
       · obtain ⟨u,rfl⟩:=hpt
         right
         refine ⟨u,⟨(mul_dvd_mul_iff_left hp.ne_zero).mp htn,hm_sf.ne_zero⟩,rfl⟩
       · left
         have hcop_pt:Nat.Coprime p t:=hp.coprime_iff_not_dvd.mpr hpt
         exact ⟨hcop_pt.symm.dvd_of_dvd_mul_left htn,hm_sf.ne_zero⟩
     · rintro (⟨htm,_⟩ | ⟨u,⟨hum,_⟩,rfl⟩)
       · exact ⟨htm.trans (hm_eq ▸ dvd_mul_left m p),hn0⟩
       · exact ⟨hm_eq ▸ mul_dvd_mul_left p hum,hn0⟩
   have hdisj:Disjoint m.divisors (m.divisors.image (p*·)):=by
     rw [disjoint_left]
     intro t ht1 ht2
     obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp ht2
     exact hpm ((dvd_mul_right p u).trans (Nat.dvd_of_mem_divisors ht1))
   rw [hdiv_eq,sum_union hdisj,sum_image (by intro a _ b _ h;exact mul_left_cancel₀ hp.ne_zero h)]
   have hmul_sum:∑ u∈m.divisors,(∏ r∈(p*u).primeFactors,f r) =f p*∑ u∈m.divisors,(∏ r∈u.primeFactors,f r):=by
     rw [mul_sum]
     refine sum_congr rfl fun u hu=>?_
     have hu0:u≠0:=(Nat.pos_of_mem_divisors hu).ne'
     have hpu_not:¬ p∣u:=fun h=>hpm (h.trans (Nat.dvd_of_mem_divisors hu))
     have hp_not_u:p∉u.primeFactors:=by rw [Nat.mem_primeFactors];intro ⟨_,h1,_⟩;exact hpu_not h1
     have hpfu:(p*u).primeFactors=insert p u.primeFactors:=by
       rw [Nat.primeFactors_mul hp.ne_zero hu0,hp.primeFactors]
       ext x;simp
     rw [hpfu,prod_insert hp_not_u]
   rw [hmul_sum,ih m hm_lt hm_sf,hpf,prod_insert hp_not_mem];ring
private lemma prod_neg_one_eq_moebius (d:ℕ) (hd:Squarefree d) : ∏ _r∈d.primeFactors,(-1:ℝ)=(ArithmeticFunction.moebius d:ℝ):=by
 induction d using Nat.strongRecOn with
 | ind n ih =>
   by_cases hn0:n=0
   · subst hn0;exact absurd hd (by simp)
   by_cases hn1:n=1
   · subst hn1;simp
   let p:=n.minFac
   have hp:p.Prime:=Nat.minFac_prime hn1
   have hpn:p∣n:=Nat.minFac_dvd n
   let m:=n/p
   have hm_eq:n=p*m:=(Nat.mul_div_cancel' hpn).symm
   have hm_lt:m<n:=Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
   have hm_sf:Squarefree m:=hd.squarefree_of_dvd (hm_eq ▸ dvd_mul_left m p)
   have hpm:¬ p∣m:=fun hdiv=>hp.not_isUnit (hd p (hm_eq ▸ mul_dvd_mul_left p hdiv))
   have hcop:Nat.Coprime p m:=hp.coprime_iff_not_dvd.mpr hpm
   have hpf:n.primeFactors=insert p m.primeFactors:=by
     rw [hm_eq,Nat.primeFactors_mul hp.ne_zero hm_sf.ne_zero,hp.primeFactors]
     ext x;simp
   have hp_not_mem:p∉m.primeFactors:=by rw [Nat.mem_primeFactors];intro ⟨_,h1,_⟩;exact hpm h1
   rw [hpf,prod_insert hp_not_mem,ih m hm_lt hm_sf,hm_eq,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,ArithmeticFunction.moebius_apply_prime hp];push_cast;rfl
private lemma sum_moebius_divisors_real (d:ℕ) (hd:Squarefree d) : ∑ t∈d.divisors,(ArithmeticFunction.moebius t:ℝ)=if d=1 then 1 else 0:=by
 have h1:∑ t∈d.divisors,(ArithmeticFunction.moebius t:ℝ) =∑ t∈d.divisors,(∏ _r∈t.primeFactors,(-1:ℝ)):=by
   refine sum_congr rfl fun t ht=>?_
   exact (prod_neg_one_eq_moebius t (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ht))).symm
 rw [h1,sum_divisors_prod_primeFactors (fun _=>(-1:ℝ)) d hd]
 by_cases hd1:d=1
 · subst hd1;simp
 · rw [if_neg hd1]
   have hd0:d≠0:=hd.ne_zero
   obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hd1
   have hmem:p∈d.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hpd,hd0⟩
   exact prod_eq_zero hmem (by ring)
private lemma primeFactors_lcm_eq_union (a b:ℕ) (ha:a≠0) (hb:b≠0) : (Nat.lcm a b).primeFactors=a.primeFactors∪b.primeFactors:=by
 have hlab:Nat.lcm a b≠0:=Nat.lcm_ne_zero ha hb
 ext p
 simp only [Nat.mem_primeFactors,Finset.mem_union,ne_eq,hlab,not_false_eq_true,and_true,ha,hb]
 constructor
 · rintro ⟨hp,hd⟩
   have hmul:p∣a*b:=hd.trans (Nat.lcm_dvd_mul a b)
   rcases hp.dvd_mul.mp hmul with h | h
   · exact Or.inl ⟨hp,h⟩
   · exact Or.inr ⟨hp,h⟩
 · rintro (⟨hp,h⟩ | ⟨hp,h⟩)
   · exact ⟨hp,h.trans (Nat.dvd_lcm_left a b)⟩
   · exact ⟨hp,h.trans (Nat.dvd_lcm_right a b)⟩
private lemma primeFactors_gcd_eq_inter (a b:ℕ) (ha:a≠0) (hb:b≠0) : (Nat.gcd a b).primeFactors=a.primeFactors∩b.primeFactors:=by
 have hgab:Nat.gcd a b≠0:=Nat.gcd_ne_zero_left ha
 ext p
 simp only [Nat.mem_primeFactors,Finset.mem_inter,ne_eq,hgab,not_false_eq_true,and_true,ha,hb]
 constructor
 · rintro ⟨hp,hd⟩
   exact ⟨⟨hp,hd.trans (Nat.gcd_dvd_left a b)⟩,⟨hp,hd.trans (Nat.gcd_dvd_right a b)⟩⟩
 · rintro ⟨⟨hp,h1⟩,⟨_,h2⟩⟩
   exact ⟨hp,Nat.dvd_gcd h1 h2⟩
private lemma squarefree_lcm_of_squarefree (a b:ℕ) (ha:Squarefree a) (hb:Squarefree b) : Squarefree (Nat.lcm a b):=by
 rw [Nat.squarefree_iff_prime_squarefree]
 intro p hp hdiv
 have hpa:¬ p*p∣a:=fun h1=>hp.not_isUnit (ha p h1)
 have hpb:¬ p*p∣b:=fun h1=>hp.not_isUnit (hb p h1)
 have ha0:a≠0:=ha.ne_zero
 have hb0:b≠0:=hb.ne_zero
 have hlab:Nat.lcm a b≠0:=Nat.lcm_ne_zero ha0 hb0
 have hfac_lcm:(Nat.lcm a b).factorization p=max (a.factorization p) (b.factorization p):=by rw [Nat.factorization_lcm ha0 hb0];rfl
 have hfac_a:a.factorization p≤1:=by
   by_contra hgt;push Not at hgt
   have h2:p^2∣a:=(hp.pow_dvd_iff_le_factorization ha0).mpr hgt
   exact hpa (by simpa [sq] using h2)
 have hfac_b:b.factorization p≤1:=by
   by_contra hgt;push Not at hgt
   have h2:p^2∣b:=(hp.pow_dvd_iff_le_factorization hb0).mpr hgt
   exact hpb (by simpa [sq] using h2)
 have hfac_ge2:2≤(Nat.lcm a b).factorization p :=(hp.pow_dvd_iff_le_factorization hlab).mp (by simpa [sq] using hdiv)
 omega
private lemma prod_primeFactors_lcm_mul_gcd (f:ℕ→ℝ) (a b:ℕ) (ha:a≠0) (hb:b≠0) : (∏ r∈(Nat.lcm a b).primeFactors,f r)*(∏ r∈(Nat.gcd a b).primeFactors,f r) =(∏ r∈a.primeFactors,f r)*(∏ r∈b.primeFactors,f r):=by
 rw [primeFactors_lcm_eq_union a b ha hb,primeFactors_gcd_eq_inter a b ha hb];exact prod_union_inter
theorem selberg_upper_bound {α:Type*} [DecidableEq α] (U:Finset α) (z:ℕ) (hz:1≤z) (Pset:Finset ℕ) (_hPset:∀ r∈Pset,r.Prime) (Bad:ℕ→Finset α) (g:ℕ→ℝ) (hg_pos:∀ r∈Pset,0<g r) (hg_lt1:∀ r∈Pset,g r<1) (Y:ℝ) (_hY:0≤Y) (Err:ℕ→ℝ) (_hErr_nn:∀ d,0≤Err d) (h_approx:∀ d1∈(Icc 1 z).filter (fun d=>Squarefree d∧∀ r∈d.primeFactors,r∈Pset),∀ d2∈(Icc 1 z).filter (fun d=>Squarefree d∧∀ r∈d.primeFactors,r∈Pset),
       let D:=Nat.lcm d1 d2
       let BadD:=U.filter (fun x=>∀ r∈D.primeFactors,x∈Bad r)
       |((BadD.card:ℝ))-(∏ r∈D.primeFactors,g r)*Y|≤Err D) :
   let Divs:=(Icc 1 z).filter (fun d=>Squarefree d∧∀ r∈d.primeFactors,r∈Pset)
   let h:=fun r=>g r/(1-g r)
   let H:=fun d=>∏ r∈d.primeFactors,h r
   let Sieved:=U.filter (fun x=>∀ r∈Pset,x∉Bad r)
   (Sieved.card:ℝ)≤Y/(∑ l∈Divs,H l)+∑ d1∈Divs,∑ d2∈Divs,Err (Nat.lcm d1 d2):=by
 classical
 intro Divs h H Sieved
 let nu:ℕ→ℝ:=fun d=>∏ r∈d.primeFactors,g r
 let BadD:ℕ→Finset α:=fun d=>U.filter (fun x=>∀ r∈d.primeFactors,x∈Bad r)
 let G:ℝ:=∑ l∈Divs,H l
 have h1_mem:1∈Divs:=by
   simp only [Divs,mem_filter,mem_Icc]
   exact ⟨⟨le_rfl,hz⟩,squarefree_one,by simp⟩
 have hh_pos:∀ r∈Pset,0<h r:=fun r hr=>div_pos (hg_pos r hr) (by linarith [hg_lt1 r hr])
 have hH_pos:∀ d∈Divs,0<H d:=by
   intro d hd
   have hsub:=(mem_filter.mp hd).2.2
   exact prod_pos fun r hr=>hh_pos r (hsub r hr)
 have hnu_pos:∀ d∈Divs,0<nu d:=by
   intro d hd
   have hsub:=(mem_filter.mp hd).2.2
   exact prod_pos fun r hr=>hg_pos r (hsub r hr)
 have hG_pos:0<G:=by
   have h1:H 1≤G:=single_le_sum (fun l hl=>(hH_pos l hl).le) h1_mem
   have hH1:H 1=1:=by simp [H]
   linarith
 have hdvd_mem:∀ d∈Divs,∀ t:ℕ,t∣d→t∈Divs:=by
   intro d hd t htd;simp only [Divs,mem_filter,mem_Icc] at hd ⊢
   have ht_pos:1≤t:=Nat.pos_of_dvd_of_pos htd hd.1.1
   have ht_le:t≤z:=(Nat.le_of_dvd hd.1.1 htd).trans hd.1.2
   have ht_sf:Squarefree t:=hd.2.1.squarefree_of_dvd htd
   refine ⟨⟨ht_pos,ht_le⟩,ht_sf,fun r hr=>hd.2.2 r ?_⟩
   rw [Nat.mem_primeFactors] at hr ⊢;exact ⟨hr.1,hr.2.1.trans htd,hd.2.1.ne_zero⟩
 let lam:ℕ→ℝ:=fun d =>
   (ArithmeticFunction.moebius d:ℝ)*(1/nu d)*(1/G) *∑ l∈Divs.filter (fun l=>d∣l),H l
 have hlam1:lam 1=1:=by
   have hflt:Divs.filter (fun l=>1∣l)=Divs:=by ext l;simp
   have hnu1:nu 1=1:=by simp [nu]
   simp only [lam,ArithmeticFunction.moebius_apply_one,Int.cast_one,hnu1,div_one,one_mul,hflt]
   change (1/G)*G=1
   exact one_div_mul_cancel hG_pos.ne'
 have hlam_abs:∀ d∈Divs,|lam d|≤1:=by
   intro d hd
   have hd_sf:Squarefree d:=(mem_filter.mp hd).2.1
   have hd_sub:=(mem_filter.mp hd).2.2
   have hd_pos:0<d:=(mem_Icc.mp (mem_filter.mp hd).1).1
   have hmu_abs:|(ArithmeticFunction.moebius d:ℝ)|=1:=by
     rw [← prod_neg_one_eq_moebius d hd_sf,abs_prod];simp
   have hsum_nn:0≤∑ l∈Divs.filter (fun l=>d∣l),H l :=sum_nonneg fun l hl=>(hH_pos l (mem_filter.mp hl).1).le
   have habs:|lam d|=(1/(nu d*G))*∑ l∈Divs.filter (fun l=>d∣l),H l:=by
     dsimp only [lam];rw [abs_mul,abs_mul,abs_mul,hmu_abs,one_mul,abs_of_pos (one_div_pos.mpr (hnu_pos d hd)),abs_of_pos (one_div_pos.mpr hG_pos),abs_of_nonneg hsum_nn];ring
   rw [habs,div_mul_eq_mul_div,one_mul,div_le_one (mul_pos (hnu_pos d hd) hG_pos)]
   let Kd:=Divs.filter (fun k=>Nat.Coprime d k∧d*k≤z)
   have hbij_l:∑ l∈Divs.filter (fun l=>d∣l),H l=H d*∑ k∈Kd,H k:=by
     rw [mul_sum]
     symm
     refine sum_bij (fun k _=>d*k) ?_ ?_ ?_ ?_
     · intro k hk
       simp only [Kd,Divs,mem_filter,mem_Icc] at hk ⊢
       obtain ⟨⟨⟨hk1,_⟩,hk_sf,hk_sub⟩,hcop,hle⟩:=hk
       refine ⟨⟨⟨by nlinarith,hle⟩,(Nat.squarefree_mul hcop).mpr ⟨hd_sf,hk_sf⟩,?_⟩,dvd_mul_right d k⟩
       intro r hr;rw [Nat.primeFactors_mul hd_sf.ne_zero hk_sf.ne_zero,Finset.mem_union] at hr
       rcases hr with h | h
       · exact hd_sub r h
       · exact hk_sub r h
     · intro k1 _ k2 _ h;exact mul_left_cancel₀ hd_pos.ne' h
     · intro l hl
       simp only [Divs,mem_filter,mem_Icc] at hl
       obtain ⟨⟨⟨hl1,hlz⟩,hl_sf,hl_sub⟩,hdl⟩:=hl
       let k:=l/d
       have hdk:d*k=l:=Nat.mul_div_cancel' hdl
       have hk_dvd:k∣l:=hdk ▸ dvd_mul_left k d
       have hk_mem:k∈Divs:=hdvd_mem l (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl1,hlz⟩,hl_sf,hl_sub⟩) k hk_dvd
       have hcop:Nat.Coprime d k:=by
         rw [Nat.coprime_iff_gcd_eq_one]
         by_contra hne
         let p:=(Nat.gcd d k).minFac
         have hp:=Nat.minFac_prime hne
         have hp1:p∣d:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_left d k)
         have hp2:p∣k:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right d k)
         exact hp.not_isUnit (hl_sf p (hdk ▸ mul_dvd_mul hp1 hp2))
       refine ⟨k,mem_filter.mpr ⟨hk_mem,hcop,hdk.symm ▸ hlz⟩,hdk⟩
     · intro k hk
       obtain ⟨hk_mem,hcop,_⟩:=mem_filter.mp hk
       have hk_sf:Squarefree k:=(mem_filter.mp hk_mem).2.1
       dsimp only [H];rw [Nat.primeFactors_mul hd_sf.ne_zero hk_sf.ne_zero,prod_union hcop.disjoint_primeFactors]
   have hH_div_nu:H d/nu d=∑ t∈d.divisors,H t:=by
     rw [sum_divisors_prod_primeFactors h d hd_sf];dsimp only [H,nu];rw [← prod_div_distrib]
     refine prod_congr rfl fun r hr=>?_
     have hgr:=hg_pos r (hd_sub r hr)
     have hgr1:=hg_lt1 r (hd_sub r hr)
     dsimp only [h]
     have h1:1-g r≠0:=by linarith
     have h2:g r≠0:=hgr.ne'
     field_simp;ring
   have hprod_le:(H d/nu d)*∑ k∈Kd,H k≤G:=by
     rw [hH_div_nu,sum_mul]
     have hsum_eq:∑ t∈d.divisors,H t*∑ k∈Kd,H k =∑ tk∈d.divisors ×ˢ Kd,H (tk.1*tk.2):=by
       rw [sum_product]
       refine sum_congr rfl fun t ht=>?_
       rw [mul_sum]
       refine sum_congr rfl fun k hk=>?_
       have htd:t∣d:=Nat.dvd_of_mem_divisors ht
       have ht0:t≠0:=(Nat.pos_of_mem_divisors ht).ne'
       have hk_mem:=(mem_filter.mp hk).1
       have hcop_dk:=(mem_filter.mp hk).2.1
       have hk0:k≠0:=(mem_filter.mp hk_mem).2.1.ne_zero
       have hcop_tk:Nat.Coprime t k:=hcop_dk.coprime_dvd_left htd
       dsimp only [H];rw [Nat.primeFactors_mul ht0 hk0,prod_union hcop_tk.disjoint_primeFactors]
     rw [hsum_eq]
     let img:=(d.divisors ×ˢ Kd).image (fun tk=>tk.1*tk.2)
     have hinj:Set.InjOn (fun tk:ℕ × ℕ=>tk.1*tk.2) (↑(d.divisors ×ˢ Kd):Set (ℕ × ℕ)):=by
       intro x hx y hy hxy;rw [Finset.mem_coe,mem_product] at hx hy
       have htx:x.1∣d:=Nat.dvd_of_mem_divisors hx.1
       have hty:y.1∣d:=Nat.dvd_of_mem_divisors hy.1
       have hcopx:Nat.Coprime d x.2:=(mem_filter.mp hx.2).2.1
       have hcopy:Nat.Coprime d y.2:=(mem_filter.mp hy.2).2.1
       dsimp only at hxy
       have hgx:Nat.gcd (x.1*x.2) d=x.1:=by rw [hcopx.symm.gcd_mul_right_cancel,Nat.gcd_eq_left htx]
       have hgy:Nat.gcd (y.1*y.2) d=y.1:=by rw [hcopy.symm.gcd_mul_right_cancel,Nat.gcd_eq_left hty]
       have h1:x.1=y.1:=by rw [← hgx,← hgy,hxy]
       have hx1_pos:x.1≠0:=(Nat.pos_of_mem_divisors hx.1).ne'
       have h2:x.2=y.2:=mul_left_cancel₀ hx1_pos (h1 ▸ hxy)
       exact Prod.ext h1 h2
     have hsub_img:img⊆Divs:=by
       intro m hm
       obtain ⟨⟨t,k⟩,htk,rfl⟩:=Finset.mem_image.mp hm
       simp only [mem_product] at htk
       have htd:t∣d:=Nat.dvd_of_mem_divisors htk.1
       have ht_le:t≤d:=Nat.le_of_dvd hd_pos htd
       have ht_pos:1≤t:=Nat.pos_of_mem_divisors htk.1
       have ht_sf:Squarefree t:=hd_sf.squarefree_of_dvd htd
       obtain ⟨hk_mem,hcop_dk,hdk_le⟩:=mem_filter.mp htk.2
       have hcop_tk:Nat.Coprime t k:=hcop_dk.coprime_dvd_left htd
       simp only [Divs,mem_filter,mem_Icc] at hk_mem ⊢
       refine ⟨⟨by nlinarith,(Nat.mul_le_mul_right k ht_le).trans hdk_le⟩,(Nat.squarefree_mul hcop_tk).mpr ⟨ht_sf,hk_mem.2.1⟩,?_⟩
       intro r hr;rw [Nat.primeFactors_mul ht_sf.ne_zero hk_mem.2.1.ne_zero,Finset.mem_union] at hr
       rcases hr with h | h
       · exact hd_sub r (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp h).1,(Nat.mem_primeFactors.mp h).2.1.trans htd,hd_sf.ne_zero⟩)
       · exact hk_mem.2.2 r h
     calc ∑ tk∈d.divisors ×ˢ Kd,H (tk.1*tk.2)
         = ∑ m∈img,H m:=(sum_image hinj).symm
       _≤∑ m∈Divs,H m:=sum_le_sum_of_subset_of_nonneg hsub_img (fun l hl _=>(hH_pos l hl).le)
   rw [hbij_l]
   have hnu_pos':=hnu_pos d hd
   have hmul:=mul_le_mul_of_nonneg_left hprod_le hnu_pos'.le
   have hrew:nu d*((H d/nu d)*∑ k∈Kd,H k)=H d*∑ k∈Kd,H k:=by field_simp [hnu_pos'.ne']
   linarith
 have hdiag:∑ d1∈Divs,∑ d2∈Divs,lam d1*lam d2*nu (Nat.lcm d1 d2)=1/G:=by
   have hnu_split:∀ d1∈Divs,∀ d2∈Divs,nu (Nat.lcm d1 d2)=nu d1*nu d2*∑ l∈(Nat.gcd d1 d2).divisors,(1/H l):=by
     intro d1 hd1 d2 hd2
     have h10:d1≠0:=(mem_filter.mp hd1).2.1.ne_zero
     have h20:d2≠0:=(mem_filter.mp hd2).2.1.ne_zero
     have hmul:=prod_primeFactors_lcm_mul_gcd g d1 d2 h10 h20
     have hgcd_mem:Nat.gcd d1 d2∈Divs:=hdvd_mem d1 hd1 _ (Nat.gcd_dvd_left d1 d2)
     have hgcd_sf:Squarefree (Nat.gcd d1 d2):=(mem_filter.mp hgcd_mem).2.1
     have hgcd_sub:=(mem_filter.mp hgcd_mem).2.2
     have hinv_nu:∑ l∈(Nat.gcd d1 d2).divisors,(1/H l)=1/nu (Nat.gcd d1 d2):=by
       have hrew:∑ l∈(Nat.gcd d1 d2).divisors,(1/H l) =∑ l∈(Nat.gcd d1 d2).divisors,(∏ r∈l.primeFactors,(1/h r)):=by
         refine sum_congr rfl fun l _=>?_
         dsimp only [H];rw [one_div,← prod_inv_distrib]
         refine prod_congr rfl fun r _=>(one_div _).symm
       rw [hrew,sum_divisors_prod_primeFactors (fun r=>1/h r) _ hgcd_sf];dsimp only [nu];rw [one_div,← prod_inv_distrib]
       refine prod_congr rfl fun r hr=>?_
       have hgr:=hg_pos r (hgcd_sub r hr)
       have hgr1:=hg_lt1 r (hgcd_sub r hr)
       dsimp only [h]
       have h1:1-g r≠0:=by linarith
       have h2:g r≠0:=hgr.ne'
       field_simp;ring
     rw [hinv_nu]
     have hgnz:nu (Nat.gcd d1 d2)≠0:=(hnu_pos _ hgcd_mem).ne'
     dsimp only [nu] at hmul hgnz ⊢;rw [mul_one_div,eq_div_iff hgnz];exact hmul
   have hstep1:∑ d1∈Divs,∑ d2∈Divs,lam d1*lam d2*nu (Nat.lcm d1 d2) =∑ l∈Divs,(1/H l)*(∑ d∈Divs.filter (fun d=>l∣d),lam d*nu d)^2:=by
     have hrew1:∑ d1∈Divs,∑ d2∈Divs,lam d1*lam d2*nu (Nat.lcm d1 d2) =∑ d1∈Divs,∑ d2∈Divs,∑ l∈Divs,
           if l∣d1∧l∣d2 then (1/H l)*(lam d1*nu d1)*(lam d2*nu d2) else 0:=by
       refine sum_congr rfl fun d1 hd1=>sum_congr rfl fun d2 hd2=>?_
       rw [hnu_split d1 hd1 d2 hd2]
       have hflt_eq:Divs.filter (fun l=>l∣d1∧l∣d2)=(Nat.gcd d1 d2).divisors:=by
         ext l
         simp only [mem_filter,Nat.mem_divisors]
         constructor
         · rintro ⟨hl,h1,h2⟩
           exact ⟨Nat.dvd_gcd h1 h2,Nat.gcd_ne_zero_left (mem_filter.mp hd1).2.1.ne_zero⟩
         · rintro ⟨hg,_⟩
           have h1:l∣d1:=hg.trans (Nat.gcd_dvd_left d1 d2)
           have h2:l∣d2:=hg.trans (Nat.gcd_dvd_right d1 d2)
           exact ⟨hdvd_mem d1 hd1 l h1,h1,h2⟩
       rw [← sum_filter,hflt_eq]
       rw [show lam d1*lam d2*(nu d1*nu d2*∑ l∈(Nat.gcd d1 d2).divisors,(1/H l)) =∑ l∈(Nat.gcd d1 d2).divisors,(1/H l)*(lam d1*nu d1)*(lam d2*nu d2) by
         rw [← sum_mul,← sum_mul];ring]
     rw [hrew1]
     have hswap:∀ f:ℕ→ℕ→ℕ→ℝ,∑ d1∈Divs,∑ d2∈Divs,∑ l∈Divs,f d1 d2 l =∑ l∈Divs,∑ d1∈Divs,∑ d2∈Divs,f d1 d2 l:=by
       intro f
       calc ∑ d1∈Divs,∑ d2∈Divs,∑ l∈Divs,f d1 d2 l
           = ∑ d1∈Divs,∑ l∈Divs,∑ d2∈Divs,f d1 d2 l :=sum_congr rfl fun _ _=>sum_comm
         _=∑ l∈Divs,∑ d1∈Divs,∑ d2∈Divs,f d1 d2 l:=sum_comm
     rw [hswap]
     refine sum_congr rfl fun l _=>?_
     rw [sq,sum_mul,mul_sum]
     have hL:∑ d1∈Divs,∑ d2∈Divs,(if l∣d1∧l∣d2 then (1/H l)*(lam d1*nu d1)*(lam d2*nu d2) else 0) =∑ d1∈Divs.filter (fun d=>l∣d),∑ d2∈Divs.filter (fun d=>l∣d),(1/H l)*(lam d1*nu d1)*(lam d2*nu d2):=by
       conv_rhs=>rw [sum_filter]
       refine sum_congr rfl fun d1 _=>?_
       by_cases h1:l∣d1
       · rw [if_pos h1]
         conv_rhs=>rw [sum_filter]
         refine sum_congr rfl fun d2 _=>by simp [h1]
       · rw [if_neg h1]
         exact sum_eq_zero fun d2 _=>by simp [h1]
     rw [hL]
     refine sum_congr rfl fun d1 _=>?_
     rw [mul_sum,mul_sum]
     refine sum_congr rfl fun d2 _=>by ring
   have hy_val:∀ l∈Divs,∑ d∈Divs.filter (fun d=>l∣d),lam d*nu d =(1/G)*(ArithmeticFunction.moebius l:ℝ)*H l:=by
     intro l hl
     have hl_sf:Squarefree l:=(mem_filter.mp hl).2.1
     have hterm:∀ d∈Divs.filter (fun d=>l∣d),lam d*nu d=(1/G)*(ArithmeticFunction.moebius d:ℝ) *∑ k∈Divs.filter (fun k=>d∣k),H k:=by
       intro d hd
       have hd_mem:=(mem_filter.mp hd).1
       have hnz:=(hnu_pos d hd_mem).ne'
       dsimp only [lam];field_simp [hnz]
     rw [sum_congr rfl hterm]
     have hswap:∑ d∈Divs.filter (fun d=>l∣d),(1/G)*(ArithmeticFunction.moebius d:ℝ)*∑ k∈Divs.filter (fun k=>d∣k),H k =(1/G)*∑ k∈Divs.filter (fun k=>l∣k),H k*∑ d∈Divs.filter (fun d=>l∣d∧d∣k),(ArithmeticFunction.moebius d:ℝ):=by
       rw [mul_sum]
       have h1:∀ d∈Divs.filter (fun d=>l∣d),(1/G)*(ArithmeticFunction.moebius d:ℝ)*∑ k∈Divs.filter (fun k=>d∣k),H k =∑ k∈Divs.filter (fun k=>l∣k),
             if d∣k then (1/G)*(ArithmeticFunction.moebius d:ℝ)*H k else 0:=by
         intro d hd
         have hld:l∣d:=(mem_filter.mp hd).2
         rw [mul_sum,← sum_filter]
         refine sum_congr ?_ (fun _ _=>rfl)
         ext k;simp only [mem_filter]
         exact ⟨fun ⟨hk,hdk⟩=>⟨⟨hk,hld.trans hdk⟩,hdk⟩,fun ⟨⟨hk,_⟩,hdk⟩=>⟨hk,hdk⟩⟩
       rw [sum_congr rfl h1,sum_comm]
       refine sum_congr rfl fun k _=>?_
       rw [mul_sum,mul_sum,← sum_filter]
       have hflt:(Divs.filter (fun d=>l∣d)).filter (fun d=>d∣k) =Divs.filter (fun d=>l∣d∧d∣k):=by ext d;simp [and_assoc]
       rw [hflt]
       refine sum_congr rfl fun d _=>by ring
     rw [hswap]
     have hinner:∀ k∈Divs.filter (fun k=>l∣k),∑ d∈Divs.filter (fun d=>l∣d∧d∣k),(ArithmeticFunction.moebius d:ℝ) =
         if k=l then (ArithmeticFunction.moebius l:ℝ) else 0:=by
       intro k hk
       have hk_mem:=(mem_filter.mp hk).1
       have hlk:l∣k:=(mem_filter.mp hk).2
       have hk_sf:Squarefree k:=(mem_filter.mp hk_mem).2.1
       let q:=k/l
       have hkq:l*q=k:=Nat.mul_div_cancel' hlk
       have hq_sf:Squarefree q:=hk_sf.squarefree_of_dvd (hkq ▸ dvd_mul_left q l)
       have hcop_lq:Nat.Coprime l q:=by
         rw [Nat.coprime_iff_gcd_eq_one]
         by_contra hne
         let p:=(Nat.gcd l q).minFac
         have hp:=Nat.minFac_prime hne
         exact hp.not_isUnit (hk_sf p (hkq ▸ mul_dvd_mul ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left l q)) ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right l q))))
       have hbij_d:∑ d∈Divs.filter (fun d=>l∣d∧d∣k),(ArithmeticFunction.moebius d:ℝ) =(ArithmeticFunction.moebius l:ℝ)*∑ t∈q.divisors,(ArithmeticFunction.moebius t:ℝ):=by
         rw [mul_sum]
         symm
         refine sum_bij (fun t _=>l*t) ?_ ?_ ?_ ?_
         · intro t ht
           have htq:t∣q:=Nat.dvd_of_mem_divisors ht
           have hltk:l*t∣k:=hkq ▸ mul_dvd_mul_left l htq
           exact mem_filter.mpr ⟨hdvd_mem k hk_mem _ hltk,dvd_mul_right l t,hltk⟩
         · intro t1 _ t2 _ h;exact mul_left_cancel₀ hl_sf.ne_zero h
         · intro d hd
           obtain ⟨_,hld,hdk⟩:=mem_filter.mp hd
           refine ⟨d/l,Nat.mem_divisors.mpr ⟨?_,hq_sf.ne_zero⟩,Nat.mul_div_cancel' hld⟩
           have:l*(d/l)∣l*q:=by rw [Nat.mul_div_cancel' hld,hkq];exact hdk
           exact (mul_dvd_mul_iff_left hl_sf.ne_zero).mp this
         · intro t ht
           have htq:t∣q:=Nat.dvd_of_mem_divisors ht
           have hcop_lt:Nat.Coprime l t:=hcop_lq.coprime_dvd_right htq
           rw [← Int.cast_mul,← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_lt]
       rw [hbij_d,sum_moebius_divisors_real q hq_sf]
       have hiff:q=1↔k=l:=by
         constructor
         · intro h1;rw [← hkq,h1,mul_one]
         · intro h1;rw [h1] at hkq;exact mul_left_cancel₀ hl_sf.ne_zero (by simpa using hkq)
       by_cases hkl:k=l
       · rw [if_pos hkl,if_pos (hiff.mpr hkl),mul_one]
       · rw [if_neg hkl,if_neg (fun h=>hkl (hiff.mp h)),mul_zero]
     rw [sum_congr rfl (fun k hk=>by rw [hinner k hk])]
     have hl_flt:l∈Divs.filter (fun k=>l∣k):=mem_filter.mpr ⟨hl,dvd_rfl⟩
     rw [sum_eq_single l]
     · rw [if_pos rfl];ring
     · intro k _ hkl;rw [if_neg hkl,mul_zero]
     · intro hnot;exact absurd hl_flt hnot
   rw [hstep1]
   have hterm2:∀ l∈Divs,(1/H l)*(∑ d∈Divs.filter (fun d=>l∣d),lam d*nu d)^2 =(1/G^2)*H l:=by
     intro l hl;rw [hy_val l hl]
     have hl_sf:Squarefree l:=(mem_filter.mp hl).2.1
     have hmu_sq:(ArithmeticFunction.moebius l:ℝ)^2=1:=by rw [← prod_neg_one_eq_moebius l hl_sf,← prod_pow];simp
     have hHnz:H l≠0:=(hH_pos l hl).ne'
     have hGnz:G≠0:=hG_pos.ne'
     calc (1/H l)*((1/G)*(ArithmeticFunction.moebius l:ℝ)*H l)^2
         = (1/G^2)*(ArithmeticFunction.moebius l:ℝ)^2*((H l)^2/H l):=by ring
       _=(1/G^2)*1*H l:=by rw [hmu_sq];field_simp [hHnz]
       _=(1/G^2)*H l:=by ring
   rw [sum_congr rfl hterm2,← mul_sum]
   change (1/G^2)*G=1/G
   field_simp [hG_pos.ne']
 let w:α→ℝ:=fun x=>∑ d∈Divs,if x∈BadD d then lam d else 0
 have hSieved_le:(Sieved.card:ℝ)≤∑ x∈U,(w x)^2:=by
   calc (Sieved.card:ℝ)=∑ _x∈Sieved,(1:ℝ):=by simp
     _=∑ x∈Sieved,(w x)^2:=by
         refine sum_congr rfl fun x hx=>?_
         have hxU:x∈U:=(mem_filter.mp hx).1
         have hx_not:∀ r∈Pset,x∉Bad r:=(mem_filter.mp hx).2
         have hwx:w x=1:=by
           dsimp only [w];rw [sum_eq_single 1]
           · have hmem1:x∈BadD 1:=by
               simp only [BadD,mem_filter,hxU,true_and,Nat.primeFactors_one,Finset.notMem_empty,IsEmpty.forall_iff,implies_true]
             rw [if_pos hmem1,hlam1]
           · intro d hd hd1
             have hnot:x∉BadD d:=by
               intro hmem
               have hd_sub:=(mem_filter.mp hd).2.2
               have hd0:d≠0:=(mem_filter.mp hd).2.1.ne_zero
               obtain ⟨r,hr,hrd⟩:=Nat.exists_prime_and_dvd hd1
               have hr_pf:r∈d.primeFactors:=Nat.mem_primeFactors.mpr ⟨hr,hrd,hd0⟩
               exact hx_not r (hd_sub r hr_pf) ((mem_filter.mp hmem).2 r hr_pf)
             rw [if_neg hnot]
           · intro hnot;exact absurd h1_mem hnot
         rw [hwx];ring
     _≤∑ x∈U,(w x)^2 :=sum_le_sum_of_subset_of_nonneg (filter_subset _ U) (fun x _ _=>sq_nonneg (w x))
 have hexpand:∑ x∈U,(w x)^2 =∑ d1∈Divs,∑ d2∈Divs,lam d1*lam d2*((BadD (Nat.lcm d1 d2)).card:ℝ):=by
   have hsq:∀ x∈U,(w x)^2 =∑ d1∈Divs,∑ d2∈Divs,if x∈BadD (Nat.lcm d1 d2) then lam d1*lam d2 else 0:=by
     intro x hxU;dsimp only [w];rw [sq,sum_mul]
     refine sum_congr rfl fun d1 hd1=>?_
     rw [mul_sum]
     refine sum_congr rfl fun d2 hd2=>?_
     have h10:d1≠0:=(mem_filter.mp hd1).2.1.ne_zero
     have h20:d2≠0:=(mem_filter.mp hd2).2.1.ne_zero
     have hiff:x∈BadD (Nat.lcm d1 d2)↔x∈BadD d1∧x∈BadD d2:=by
       simp only [BadD,mem_filter,hxU,true_and,primeFactors_lcm_eq_union d1 d2 h10 h20,Finset.mem_union];exact ⟨fun h=>⟨fun r hr=>h r (Or.inl hr),fun r hr=>h r (Or.inr hr)⟩,fun ⟨h1,h2⟩ r hr=>hr.elim (h1 r) (h2 r)⟩
     by_cases h1:x∈BadD d1 <;> by_cases h2:x∈BadD d2
     · rw [if_pos h1,if_pos h2,if_pos (hiff.mpr ⟨h1,h2⟩)]
     · rw [if_pos h1,if_neg h2,mul_zero,if_neg (fun h=>h2 (hiff.mp h).2)]
     · rw [if_neg h1,zero_mul,if_neg (fun h=>h1 (hiff.mp h).1)]
     · rw [if_neg h1,zero_mul,if_neg (fun h=>h1 (hiff.mp h).1)]
   rw [sum_congr rfl hsq,sum_comm]
   refine sum_congr rfl fun d1 _=>?_
   rw [sum_comm]
   refine sum_congr rfl fun d2 _=>?_
   rw [← sum_filter,sum_const,nsmul_eq_mul]
   have hsub:U.filter (fun x=>x∈BadD (Nat.lcm d1 d2))=BadD (Nat.lcm d1 d2):=by ext x;simp only [mem_filter,BadD];tauto
   rw [hsub];ring
 have hmain_err:∑ d1∈Divs,∑ d2∈Divs,lam d1*lam d2*((BadD (Nat.lcm d1 d2)).card:ℝ) ≤ Y/G+∑ d1∈Divs,∑ d2∈Divs,Err (Nat.lcm d1 d2):=by
   have hsplit:∑ d1∈Divs,∑ d2∈Divs,lam d1*lam d2*((BadD (Nat.lcm d1 d2)).card:ℝ) =Y*(∑ d1∈Divs,∑ d2∈Divs,lam d1*lam d2*nu (Nat.lcm d1 d2)) +∑ d1∈Divs,∑ d2∈Divs,lam d1*lam d2*(((BadD (Nat.lcm d1 d2)).card:ℝ)-nu (Nat.lcm d1 d2)*Y):=by
     rw [mul_sum,← sum_add_distrib]
     refine sum_congr rfl fun d1 _=>?_
     rw [mul_sum,← sum_add_distrib]
     refine sum_congr rfl fun d2 _=>by ring
   rw [hsplit,hdiag,mul_one_div]
   apply add_le_add le_rfl
   refine sum_le_sum fun d1 hd1=>sum_le_sum fun d2 hd2=>?_
   have h1:=h_approx d1 hd1 d2 hd2
   dsimp only at h1
   have hl1:=hlam_abs d1 hd1
   have hl2:=hlam_abs d2 hd2
   calc lam d1*lam d2*(((BadD (Nat.lcm d1 d2)).card:ℝ)-nu (Nat.lcm d1 d2)*Y)
       ≤ |lam d1*lam d2*(((BadD (Nat.lcm d1 d2)).card:ℝ)-nu (Nat.lcm d1 d2)*Y)|:=le_abs_self _
     _=|lam d1| *|lam d2| *|((BadD (Nat.lcm d1 d2)).card:ℝ)-nu (Nat.lcm d1 d2)*Y|:=by rw [abs_mul,abs_mul]
     _≤1*1*Err (Nat.lcm d1 d2):=by
         have ha:|lam d1| *|lam d2|≤1*1:=mul_le_mul hl1 hl2 (abs_nonneg _) (by norm_num)
         exact mul_le_mul ha h1 (abs_nonneg _) (by norm_num)
     _=Err (Nat.lcm d1 d2):=by ring
 exact hSieved_le.trans (hexpand ▸ hmain_err)
noncomputable def SL2Mod (r:ℕ) [NeZero r]:Finset (ZMod r × ZMod r × ZMod r × ZMod r) :=(univ:Finset (ZMod r × ZMod r × ZMod r × ZMod r)).filter
   (fun g=>g.1*g.2.2.2-g.2.1*g.2.2.1=1)
open Classical in
noncomputable def BadModD (badPred:∀ r,(ZMod r × ZMod r × ZMod r × ZMod r)→Prop) (D:ℕ) [NeZero D]:Finset (ZMod D × ZMod D × ZMod D × ZMod D) :=(SL2Mod D).filter (fun g0=>∀ r∈D.primeFactors,∀ hr:r∣D,badPred r (ZMod.castHom hr (ZMod r) g0.1,ZMod.castHom hr (ZMod r) g0.2.1,ZMod.castHom hr (ZMod r) g0.2.2.1,ZMod.castHom hr (ZMod r) g0.2.2.2))
open Classical in
noncomputable def badCount (badPred:∀ r,(ZMod r × ZMod r × ZMod r × ZMod r)→Prop) (r:ℕ):ℕ :=
 if h:0<r then
   letI:NeZero r:=⟨h.ne'⟩
   ((SL2Mod r).filter (badPred r)).card
 else 0
private lemma zmod_ringHom_eq_castHom {n m:ℕ} [NeZero n] (h:m∣n) (f:ZMod n →+* ZMod m) (x:ZMod n):f x=ZMod.castHom h (ZMod m) x:=by
 have hx:((x.val:ℕ):ZMod n)=x:=ZMod.natCast_zmod_val x
 rw [← hx,map_natCast,map_natCast]
lemma card_badModD_eq_prod (badPred:∀ r,(ZMod r × ZMod r × ZMod r × ZMod r)→Prop) (D:ℕ) (hD:Squarefree D) [hNe:NeZero D] : (BadModD badPred D).card=∏ r∈D.primeFactors,badCount badPred r:=by
 classical
 revert hNe
 induction D using Nat.strongRecOn with
 | ind n ih =>
   intro hNe
   by_cases hn0:n=0
   · subst hn0;exact absurd hD (by simp)
   by_cases hn1:n=1
   · subst hn1
     have hsub:Subsingleton (ZMod 1 × ZMod 1 × ZMod 1 × ZMod 1):=inferInstance
     have hall:BadModD badPred 1=univ:=by
       ext g
       simp only [BadModD,SL2Mod,mem_filter,mem_univ,true_and,Nat.primeFactors_one,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true];exact (iff_true _).mpr (Subsingleton.elim (α:=ZMod 1) _ _)
     rw [hall,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,ZMod.card,Nat.primeFactors_one,prod_empty];norm_num
   let p:=n.minFac
   have hp:p.Prime:=Nat.minFac_prime hn1
   have hpn:p∣n:=Nat.minFac_dvd n
   let m:=n/p
   have hm_eq:n=p*m:=(Nat.mul_div_cancel' hpn).symm
   have hm_lt:m<n:=Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
   have hm_sf:Squarefree m:=hD.squarefree_of_dvd (hm_eq ▸ dvd_mul_left m p)
   have hpm:¬ p∣m:=fun hdiv=>hp.not_isUnit (hD p (hm_eq ▸ mul_dvd_mul_left p hdiv))
   have hcop:Nat.Coprime p m:=hp.coprime_iff_not_dvd.mpr hpm
   have:NeZero p:=⟨hp.ne_zero⟩
   have:NeZero m:=⟨hm_sf.ne_zero⟩
   have:NeZero (p*m):=⟨mul_ne_zero hp.ne_zero hm_sf.ne_zero⟩
   have hpf:n.primeFactors=insert p m.primeFactors:=by
     rw [hm_eq,Nat.primeFactors_mul hp.ne_zero hm_sf.ne_zero,hp.primeFactors]
     ext x;simp
   have hp_not_mem:p∉m.primeFactors:=by rw [Nat.mem_primeFactors];intro ⟨_,h1,_⟩;exact hpm h1
   have hcast_eq:ZMod n ≃+* ZMod p × ZMod m :=(ZMod.ringEquivCongr hm_eq).trans (ZMod.chineseRemainder hcop)
   let e1:ZMod n →+* ZMod p:=(RingHom.fst (ZMod p) (ZMod m)).comp hcast_eq.toRingHom
   let e2:ZMod n →+* ZMod m:=(RingHom.snd (ZMod p) (ZMod m)).comp hcast_eq.toRingHom
   have he1:∀ x:ZMod n,e1 x=ZMod.castHom hpn (ZMod p) x:=zmod_ringHom_eq_castHom hpn e1
   have hmn:m∣n:=hm_eq ▸ dvd_mul_left m p
   have he2:∀ x:ZMod n,e2 x=ZMod.castHom hmn (ZMod m) x:=zmod_ringHom_eq_castHom hmn e2
   have hcard_prod:(BadModD badPred n).card =(((SL2Mod p).filter (badPred p)) ×ˢ (BadModD badPred m)).card:=by
     refine card_bij
       (fun g _=>((e1 g.1,e1 g.2.1,e1 g.2.2.1,e1 g.2.2.2),(e2 g.1,e2 g.2.1,e2 g.2.2.1,e2 g.2.2.2))) ?_ ?_ ?_
     · intro g hg
       simp only [BadModD,SL2Mod,mem_filter,mem_univ,true_and] at hg
       obtain ⟨hdet,hbad⟩:=hg
       rw [mem_product]
       constructor
       · simp only [SL2Mod,mem_filter,mem_univ,true_and]
         refine ⟨?_,?_⟩
         · have:=congrArg e1 hdet;simpa using this
         · simp only [he1]
           exact hbad p (hpf ▸ mem_insert_self p _) hpn
       · simp only [BadModD,SL2Mod,mem_filter,mem_univ,true_and]
         refine ⟨by have:=congrArg e2 hdet;simpa using this,fun r hr hrm=>?_⟩
         have hrn:r∣n:=hrm.trans hmn
         have hcomp:∀ x:ZMod n,ZMod.castHom hrm (ZMod r) (e2 x)=ZMod.castHom hrn (ZMod r) x :=zmod_ringHom_eq_castHom hrn ((ZMod.castHom hrm (ZMod r)).comp e2)
         simp only [hcomp];exact hbad r (hpf ▸ mem_insert_of_mem hr) hrn
     · intro g1 _ g2 _ heq
       have ⟨h1,h2⟩:=Prod.mk.inj heq
       have hinj:∀ x y:ZMod n,e1 x=e1 y→e2 x=e2 y→x=y:=by
         intro x y hx1 hx2;exact hcast_eq.injective (Prod.ext hx1 hx2)
       exact Prod.ext (hinj _ _ (congrArg (fun t=>t.1) h1) (congrArg (fun t=>t.1) h2))
         (Prod.ext (hinj _ _ (congrArg (fun t=>t.2.1) h1) (congrArg (fun t=>t.2.1) h2)) (Prod.ext (hinj _ _ (congrArg (fun t=>t.2.2.1) h1) (congrArg (fun t=>t.2.2.1) h2)) (hinj _ _ (congrArg (fun t=>t.2.2.2) h1) (congrArg (fun t=>t.2.2.2) h2))))
     · intro gp hgp
       rw [mem_product] at hgp
       obtain ⟨hp_mem,hm_mem⟩:=hgp
       simp only [SL2Mod,mem_filter,mem_univ,true_and] at hp_mem;simp only [BadModD,SL2Mod,mem_filter,mem_univ,true_and] at hm_mem
       let a:=hcast_eq.symm (gp.1.1,gp.2.1)
       let b:=hcast_eq.symm (gp.1.2.1,gp.2.2.1)
       let c:=hcast_eq.symm (gp.1.2.2.1,gp.2.2.2.1)
       let d:=hcast_eq.symm (gp.1.2.2.2,gp.2.2.2.2)
       have ha1:e1 a=gp.1.1:=by simp [e1,a]
       have hb1:e1 b=gp.1.2.1:=by simp [e1,b]
       have hc1:e1 c=gp.1.2.2.1:=by simp [e1,c]
       have hd1:e1 d=gp.1.2.2.2:=by simp [e1,d]
       have ha2:e2 a=gp.2.1:=by simp [e2,a]
       have hb2:e2 b=gp.2.2.1:=by simp [e2,b]
       have hc2:e2 c=gp.2.2.2.1:=by simp [e2,c]
       have hd2:e2 d=gp.2.2.2.2:=by simp [e2,d]
       refine ⟨(a,b,c,d),?_,?_⟩
       · simp only [BadModD,SL2Mod,mem_filter,mem_univ,true_and]
         refine ⟨?_,fun r hr hrn=>?_⟩
         · apply hcast_eq.injective
           apply Prod.ext
           · change e1 (a*d-b*c)=e1 1
             simp only [map_sub,map_mul,map_one,ha1,hb1,hc1,hd1];exact hp_mem.1
           · change e2 (a*d-b*c)=e2 1
             simp only [map_sub,map_mul,map_one,ha2,hb2,hc2,hd2];exact hm_mem.1
         · rw [hpf,Finset.mem_insert] at hr
           rcases hr with rfl | hrm_pf
           · simp only [← he1,ha1,hb1,hc1,hd1]
             exact hp_mem.2
           · have hrm:r∣m:=Nat.dvd_of_mem_primeFactors hrm_pf
             have hcomp:∀ x:ZMod n,ZMod.castHom hrn (ZMod r) x=ZMod.castHom hrm (ZMod r) (e2 x) :=fun x=>(zmod_ringHom_eq_castHom hrn ((ZMod.castHom hrm (ZMod r)).comp e2) x).symm
             simp only [hcomp,ha2,hb2,hc2,hd2];exact hm_mem.2 r hrm_pf hrm
       · exact Prod.ext (Prod.ext ha1 (Prod.ext hb1 (Prod.ext hc1 hd1)))
           (Prod.ext ha2 (Prod.ext hb2 (Prod.ext hc2 hd2)))
   rw [hcard_prod,card_product,hpf,prod_insert hp_not_mem,ih m hm_lt hm_sf]
   congr 1
   simp only [badCount,hp.pos,↓reduceDIte]
lemma card_badD_eq_sum_congSL2 (badPred:∀ r,(ZMod r × ZMod r × ZMod r × ZMod r)→Prop) (R C_small D:ℕ) (hD:Squarefree D) [NeZero D] :
   let U:Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
       (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
   let Bad:ℕ→Finset (ℤ × ℤ × ℤ):=fun r =>
     letI:=Classical.decPred (badPred r)
     U.filter (fun acd=>badPred r ((acd.1:ZMod r),(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod r),(acd.2.1:ZMod r),(acd.2.2:ZMod r)))
   let BadD:=U.filter (fun acd=>∀ r∈D.primeFactors,acd∈Bad r)
   let Cong:=fun g0:ZMod D × ZMod D × ZMod D × ZMod D =>
     U.filter (fun acd =>(acd.1:ZMod D)=g0.1 ∧(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod D)=g0.2.1 ∧(acd.2.1:ZMod D)=g0.2.2.1 ∧(acd.2.2:ZMod D)=g0.2.2.2)
   BadD.card=∑ g0∈BadModD badPred D,(Cong g0).card:=by
 classical
 let _:=hD
 intro U Bad BadD Cong
 let φ:ℤ × ℤ × ℤ→ZMod D × ZMod D × ZMod D × ZMod D:=fun acd =>
   ((acd.1:ZMod D),(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod D),(acd.2.1:ZMod D),(acd.2.2:ZMod D))
 have hmaps:∀ acd∈BadD,φ acd∈BadModD badPred D:=by
   intro acd hacd
   have hacdU:acd∈U:=(mem_filter.mp hacd).1
   have hacdBad:=(mem_filter.mp hacd).2
   have hcdvd:acd.2.1∣(acd.1*acd.2.2-1):=(mem_filter.mp hacdU).2
   have hdetZ:acd.1*acd.2.2-((acd.1*acd.2.2-1)/acd.2.1)*acd.2.1=1:=by
     have hm:=Int.ediv_mul_cancel hcdvd
     linarith
   simp only [BadModD,SL2Mod,mem_filter,mem_univ,true_and,φ]
   refine ⟨?_,fun r hr hrD=>?_⟩
   · have:=congrArg (Int.cast (R:=ZMod D)) hdetZ
     simpa using this
   · simp only [map_intCast]
     have hbr:=hacdBad r hr
     simp only [Bad,mem_filter] at hbr;exact hbr.2
 rw [card_eq_sum_card_fiberwise hmaps]
 refine sum_congr rfl fun g0 hg0=>?_
 congr 1
 ext acd
 simp only [mem_filter,Cong,BadD,Bad,φ,Prod.ext_iff]
 constructor
 · rintro ⟨⟨hU,_⟩,h1,h2,h3,h4⟩
   exact ⟨hU,h1,h2,h3,h4⟩
 · rintro ⟨hU,h1,h2,h3,h4⟩
   refine ⟨⟨hU,fun r hr=>⟨hU,?_⟩⟩,h1,h2,h3,h4⟩
   have hrD:r∣D:=Nat.dvd_of_mem_primeFactors hr
   have hbg_all:=(mem_filter.mp hg0).2
   have hbg:=hbg_all r hr hrD
   rw [← h1,← h2,← h3,← h4] at hbg;simpa only [map_intCast] using hbg
private lemma sum_prime_inv_sq_le_two (S:Finset ℕ) : ∑ r∈S,(1:ℝ)/(r:ℝ)^2≤2:=by
 have hsumm:Summable (fun n:ℕ=>(1:ℝ)/(n:ℝ)^2) :=Real.summable_one_div_nat_pow.mpr one_lt_two
 have hle_tsum:∑ r∈S,(1:ℝ)/(r:ℝ)^2≤∑' n:ℕ,(1:ℝ)/(n:ℝ)^2 :=hsumm.sum_le_tsum S (fun _ _=>by positivity)
 have htsum_le:∑' n:ℕ,(1:ℝ)/(n:ℝ)^2≤2:=by
   rw [hasSum_zeta_two.tsum_eq]
   have hpi:pi<3.15:=Real.pi_lt_d2
   have hpi0:0<pi:=pi_pos
   nlinarith
 exact hle_tsum.trans htsum_le
lemma selberg_G_lower_bound (p:ℕ) (hp:p.Prime) (hp300:300<p) (σ:ℤ) (hσ:σ=(p:ℤ)∨σ=-(p:ℤ)) (g:ℕ→ℝ) (hg_loc:∀ r:ℕ,r.Prime→10*p^2<r →
     |g r-(6+2*(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ) +(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ))/(r:ℝ)|≤25/(r:ℝ)^2 ∧
     2/(r:ℝ)≤g r∧g r≤10/(r:ℝ))
   (h_mert_inv:∃ C:ℝ,∀ y:ℕ,3≤y → log (log (y:ℝ))-C≤∑ r∈(Icc 1 y).filter Nat.Prime,(1:ℝ)/(r:ℝ))
   (h_jac1:∃ C:ℝ,∀ y:ℕ,2≤y →
     |∑ r∈(Icc 1 y).filter Nat.Prime,(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ)|≤C)
   (h_jac2:∃ C:ℝ,∀ y:ℕ,2≤y →
     |∑ r∈(Icc 1 y).filter Nat.Prime,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ)|≤C)
   (h_rankin:∀ (r0:ℕ) (h:ℕ→ℝ),(∀ r,r.Prime→ r0<r→0≤h r) → (∀ r,r.Prime→ r0<r→h r≤10/(r:ℝ)) → ∃ Z0:ℕ,∀ z:ℕ,Z0≤z →
       let y:=Nat.floor ((z:ℝ)^((1:ℝ)/60))
       let Pset:=(Ioc r0 z).filter Nat.Prime
       let Py:=(Ioc r0 y).filter Nat.Prime
       (1/2:ℝ)*∏ r∈Py,(1+h r) ≤ ∑ l∈(Icc 1 z).filter (fun l=>Squarefree l∧∀ r∈l.primeFactors,r∈Pset),∏ r∈l.primeFactors,h r) :
   ∃ (Z0:ℕ) (cG:ℝ),0< cG∧∀ z:ℕ,Z0≤z →
     let y:=Nat.floor ((z:ℝ)^((1:ℝ)/60))
     let Pset:=(Ioc (10*p^2) z).filter Nat.Prime
     let Divs:=(Icc 1 z).filter (fun l=>Squarefree l∧∀ r∈l.primeFactors,r∈Pset)
     cG*(log (y:ℝ))^6≤∑ l∈Divs,∏ r∈l.primeFactors,(g r/(1-g r)):=by
 let _:=hp
 let _:=hσ
 let r0:ℕ:=10*p^2
 let h:ℕ→ℝ:=fun r=>g r/(1-g r)
 have hr0_big:900000<r0:=by dsimp only [r0];nlinarith
 have hg_lt_half:∀ r:ℕ,r.Prime→ r0<r→ g r<1/2:=by
   intro r hr hgt
   have h1:=(hg_loc r hr hgt).2.2
   have hrR:(900000:ℝ)<(r:ℝ):=by exact_mod_cast (hr0_big.trans hgt)
   have:10/(r:ℝ)<1/2:=by rw [div_lt_div_iff₀ (by positivity) (by norm_num)];linarith
   linarith
 have hh0:∀ r,r.Prime→ r0<r→0≤h r:=by
   intro r hr hgt
   have hrpos:(0:ℝ)<(r:ℝ):=by exact_mod_cast hr.pos
   have hpos:0<g r:=lt_of_lt_of_le (by positivity) (hg_loc r hr hgt).2.1
   have h1:0<1-g r:=by linarith [hg_lt_half r hr hgt]
   exact div_nonneg hpos.le h1.le
 have hh1:∀ r,r.Prime→ r0<r→h r≤10/(r:ℝ):=by
   intro r hr hgt
   have hloc:=(hg_loc r hr hgt).1
   have hrR:(900000:ℝ)<(r:ℝ):=by exact_mod_cast (hr0_big.trans hgt)
   have hrpos:(0:ℝ)<(r:ℝ):=by positivity
   have hj1:(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)≤1:=by
     rcases jacobiSym.trichotomy ((p:ℤ)^2-4*σ) r with h | h | h <;> simp [h]
   have hj2:(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)≤1:=by
     rcases jacobiSym.trichotomy ((p:ℤ)^2+4*σ) r with h | h | h <;> simp [h]
   have hg_ub:g r≤9/(r:ℝ)+25/(r:ℝ)^2:=by
     have h1:=(abs_le.mp hloc).2
     have hnum:(6+2*(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ) +(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ))/(r:ℝ)≤9/(r:ℝ) :=div_le_div_of_nonneg_right (by linarith) hrpos.le
     linarith
   have hg_ub2:g r≤(91/10:ℝ)/(r:ℝ):=by
     have h25:25/(r:ℝ)^2≤(1/10:ℝ)/(r:ℝ):=by rw [div_le_div_iff₀ (sq_pos_of_pos hrpos) hrpos];nlinarith
     have heq:9/(r:ℝ)+(1/10:ℝ)/(r:ℝ)=(91/10:ℝ)/(r:ℝ):=by ring
     linarith
   have h1mg:0<1-g r:=by linarith [hg_lt_half r hr hgt]
   dsimp only [h];rw [div_le_div_iff₀ h1mg hrpos]
   have hgr_mul:g r*(r:ℝ)≤91/10:=(le_div_iff₀ hrpos).mp hg_ub2
   have hg_nn:0≤g r:=le_trans (by positivity) (hg_loc r hr hgt).2.1
   nlinarith [hg_lt_half r hr hgt]
 obtain ⟨Z_rk,hZ_rk⟩:=h_rankin r0 h hh0 hh1
 obtain ⟨Cm,hCm⟩:=h_mert_inv
 obtain ⟨Cj1,hCj1⟩:=h_jac1
 obtain ⟨Cj2,hCj2⟩:=h_jac2
 let P_init:=(Icc 1 r0).filter Nat.Prime
 let C_init:ℝ:=∑ r∈P_init,(1:ℝ)/(r:ℝ)
 let C_tot:ℝ:=6*Cm+2*Cj1+Cj2+9*C_init+50
 let Y0:ℕ:=max 3 (r0+1)
 refine ⟨max Z_rk (Y0^60),(1/2:ℝ)*Real.exp (-C_tot),by positivity,?_⟩
 intro z hz;dsimp only
 set y:=Nat.floor ((z:ℝ)^((1:ℝ)/60))
 set Pset:=(Ioc r0 z).filter Nat.Prime
 set Py:=(Ioc r0 y).filter Nat.Prime
 set Divs:=(Icc 1 z).filter (fun l=>Squarefree l∧∀ r∈l.primeFactors,r∈Pset)
 have hz_rk:Z_rk≤z:=(le_max_left _ _).trans hz
 have hz_Y0:Y0^60≤z:=(le_max_right _ _).trans hz
 have hy_ge:Y0≤y:=by
   apply Nat.le_floor
   have h1:((Y0:ℝ)^(60:ℕ))^((1:ℝ)/60)≤(z:ℝ)^((1:ℝ)/60):=by
     apply rpow_le_rpow (by positivity) _ (by norm_num)
     exact_mod_cast hz_Y0
   have h2:((Y0:ℝ)^(60:ℕ))^((1:ℝ)/60)=(Y0:ℝ):=by
     rw [← rpow_natCast,← rpow_mul (by positivity)]
     norm_num
   linarith
 have hy3:3≤y:=(le_max_left _ _).trans hy_ge
 have hy_gt_r0:r0<y:=by have:=(le_max_right 3 (r0+1)).trans hy_ge;omega
 have hrk:=hZ_rk z hz_rk
 dsimp only at hrk
 have hexp_le:Real.exp (∑ r∈Py,g r)≤∏ r∈Py,(1+h r):=by
   rw [Real.exp_sum]
   refine prod_le_prod (fun _ _=>(exp_pos _).le) fun r hr=>?_
   have hrp:r.Prime:=(mem_filter.mp hr).2
   have hgt:r0<r:=(mem_Ioc.mp (mem_filter.mp hr).1).1
   have h1mg:0<1-g r:=by linarith [hg_lt_half r hrp hgt]
   have hadd:1+h r=(1-g r)⁻¹:=by dsimp only [h];field_simp [h1mg.ne'];ring
   rw [hadd]
   have hexp_neg:1-g r≤Real.exp (-(g r)):=by
     have:=add_one_le_exp (-(g r));linarith
   rw [exp_neg] at hexp_neg;exact (le_inv_comm₀ (exp_pos _) h1mg).mpr hexp_neg
 have hsplit_prime:(Icc 1 y).filter Nat.Prime=P_init∪Py:=by
   ext r
   simp only [P_init,Py,Finset.mem_union,mem_filter,mem_Icc,mem_Ioc]
   constructor
   · rintro ⟨⟨h1,h2⟩,hp'⟩
     by_cases hle:r≤r0
     · exact Or.inl ⟨⟨h1,hle⟩,hp'⟩
     · exact Or.inr ⟨⟨by omega,h2⟩,hp'⟩
   · rintro (⟨⟨h1,h2⟩,hp'⟩ | ⟨⟨h1,h2⟩,hp'⟩)
     · exact ⟨⟨h1,h2.trans hy_gt_r0.le⟩,hp'⟩
     · exact ⟨⟨by omega,h2⟩,hp'⟩
 have hdisj_prime:Disjoint P_init Py:=by
   rw [disjoint_left]
   intro r h1 h2
   have:=(mem_Icc.mp (mem_filter.mp h1).1).2
   have:=(mem_Ioc.mp (mem_filter.mp h2).1).1
   omega
 have hsum_inv_Py:log (log (y:ℝ))-Cm-C_init≤∑ r∈Py,(1:ℝ)/(r:ℝ):=by
   have hm:=hCm y hy3
   rw [hsplit_prime,sum_union hdisj_prime] at hm;dsimp only [C_init] at hm ⊢;linarith
 have hsum_j1_Py:|∑ r∈Py,(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ)|≤Cj1+C_init:=by
   have hj:=hCj1 y (by omega)
   rw [hsplit_prime,sum_union hdisj_prime] at hj
   have hinit:|∑ r∈P_init,(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ)|≤C_init:=by
     calc |_|≤∑ r∈P_init,|(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ)|:=abs_sum_le_sum_abs _ _
       _≤∑ r∈P_init,(1:ℝ)/(r:ℝ):=by
           refine sum_le_sum fun r _=>?_
           rw [abs_div,abs_of_nonneg (a:=(r:ℝ)) (Nat.cast_nonneg r)]
           apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
           rcases jacobiSym.trichotomy ((p:ℤ)^2-4*σ) r with h | h | h <;> simp [h]
   have htri:=abs_sub (∑ r∈P_init,(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ) +∑ r∈Py,(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ))
     (∑ r∈P_init,(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ))
   have hsimp:(∑ r∈P_init,(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ) +∑ r∈Py,(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ)) - ∑ r∈P_init,(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ) =∑ r∈Py,(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ):=by ring
   rw [hsimp] at htri;linarith
 have hsum_j2_Py:|∑ r∈Py,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ)|≤Cj2+C_init:=by
   have hj:=hCj2 y (by omega)
   rw [hsplit_prime,sum_union hdisj_prime] at hj
   have hinit:|∑ r∈P_init,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ)|≤C_init:=by
     calc |_|≤∑ r∈P_init,|(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ)|:=abs_sum_le_sum_abs _ _
       _≤∑ r∈P_init,(1:ℝ)/(r:ℝ):=by
           refine sum_le_sum fun r _=>?_
           rw [abs_div,abs_of_nonneg (a:=(r:ℝ)) (Nat.cast_nonneg r)]
           apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
           rcases jacobiSym.trichotomy ((p:ℤ)^2+4*σ) r with h | h | h <;> simp [h]
   have htri:=abs_sub (∑ r∈P_init,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ) +∑ r∈Py,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ))
     (∑ r∈P_init,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ))
   have hsimp:(∑ r∈P_init,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ) +∑ r∈Py,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ)) - ∑ r∈P_init,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ) =∑ r∈Py,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ):=by ring
   rw [hsimp] at htri;linarith
 have hsum_sq_Py:∑ r∈Py,(1:ℝ)/(r:ℝ)^2≤2 :=sum_prime_inv_sq_le_two Py
 have hsum_g_ge:6*log (log (y:ℝ))-C_tot≤∑ r∈Py,g r:=by
   have hterm:∀ r∈Py,6*((1:ℝ)/(r:ℝ)) +2*((jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ)) +((jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ)) - 25*((1:ℝ)/(r:ℝ)^2)≤g r:=by
     intro r hr
     have hrp:=(mem_filter.mp hr).2
     have hgt:=(mem_Ioc.mp (mem_filter.mp hr).1).1
     have hloc:=(abs_le.mp (hg_loc r hrp hgt).1).1
     have hrew:(6+2*(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ) +(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ))/(r:ℝ) =6*((1:ℝ)/(r:ℝ)) +2*((jacobiSym ((p:ℤ)^2-4*σ) r:ℝ)/(r:ℝ)) +((jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ)):=by ring
     have h25:25/(r:ℝ)^2=25*((1:ℝ)/(r:ℝ)^2):=by ring
     linarith
   have hsum_lb:=sum_le_sum hterm
   simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hsum_lb
   have hj1_lb:=(abs_le.mp hsum_j1_Py).1
   have hj2_lb:=(abs_le.mp hsum_j2_Py).1
   dsimp only [C_tot];linarith
 have hlogy_pos:0<log (y:ℝ):=log_pos (by exact_mod_cast (by omega:1<y))
 have hexp_eq:(1/2:ℝ)*Real.exp (-C_tot)*(log (y:ℝ))^6 =(1/2:ℝ)*Real.exp (6*log (log (y:ℝ))-C_tot):=by
   rw [sub_eq_add_neg,exp_add,show (6:ℝ)*log (log (y:ℝ)) =((6:ℕ):ℝ)*log (log (y:ℝ)) by norm_num,Real.exp_nat_mul,exp_log hlogy_pos]
   ring
 rw [hexp_eq]
 calc (1/2:ℝ)*Real.exp (6*log (log (y:ℝ))-C_tot)
     ≤ (1/2:ℝ)*Real.exp (∑ r∈Py,g r) :=mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsum_g_ge) (by norm_num)
   _≤(1/2:ℝ)*∏ r∈Py,(1+h r) :=mul_le_mul_of_nonneg_left hexp_le (by norm_num)
   _≤∑ l∈Divs,∏ r∈l.primeFactors,h r:=hrk
private lemma pow_le_two_pow_div (k:ℕ) (a:ℝ) (ha:0<a) : ∃ M0:ℕ,∀ m:ℕ,M0≤ m→((m:ℝ)+1)^k≤((2^m:ℕ):ℝ)^a:=by
 have hlog2:(1/2:ℝ)<log 2:=by linarith [Real.log_two_gt_d9]
 let c:ℝ:=a*log 2
 have hc:0< c:=mul_pos ha (by linarith)
 let B:ℝ:=2^k*((Nat.factorial (k+1):ℝ)/c^(k+1))
 refine ⟨max 1 (Nat.ceil B+1),fun m hm=>?_⟩
 have hm1:1≤ m:=(le_max_left _ _).trans hm
 have hmR:(1:ℝ)≤(m:ℝ):=by exact_mod_cast hm1
 have hm_pos:(0:ℝ)<(m:ℝ):=by positivity
 have hm_gt:B<(m:ℝ):=by
   have hceil:Nat.ceil B+1≤ m:=(le_max_right _ _).trans hm
   have h1:B≤(Nat.ceil B:ℝ):=Nat.le_ceil B
   have h2:(Nat.ceil B:ℝ)+1≤(m:ℝ):=by exact_mod_cast hceil
   linarith
 have hexp_eq:((2^m:ℕ):ℝ)^a=Real.exp (c*(m:ℝ)):=by
   rw [Nat.cast_pow,Nat.cast_ofNat,← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2)]
   rw [Real.rpow_def_of_pos (by norm_num:(0:ℝ)<2)]
   congr 1;dsimp only [c];ring
 rw [hexp_eq]
 have hcm_nn:0≤ c*(m:ℝ):=by positivity
 have htay:(c*(m:ℝ))^(k+1)/(Nat.factorial (k+1):ℝ)≤Real.exp (c*(m:ℝ)) :=Real.pow_div_factorial_le_exp (c*(m:ℝ)) hcm_nn (k+1)
 have hm1_le:((m:ℝ)+1)^k≤2^k*(m:ℝ)^k:=by
   have h1:(m:ℝ)+1≤2*(m:ℝ):=by linarith
   calc ((m:ℝ)+1)^k≤(2*(m:ℝ))^k:=pow_le_pow_left₀ (by positivity) h1 k
     _=2^k*(m:ℝ)^k:=mul_pow _ _ _
 have hfac_pos:(0:ℝ)<(Nat.factorial (k+1):ℝ):=by exact_mod_cast Nat.factorial_pos (k+1)
 have hcmp:2^k*(m:ℝ)^k≤(c*(m:ℝ))^(k+1)/(Nat.factorial (k+1):ℝ):=by
   rw [le_div_iff₀ hfac_pos,mul_pow,pow_succ]
   have h1:2^k*(Nat.factorial (k+1):ℝ)≤ c^(k+1)*(m:ℝ):=by
     have hB:B*c^(k+1)=2^k*(Nat.factorial (k+1):ℝ):=by dsimp only [B];field_simp [hc.ne']
     have hmul:=mul_le_mul_of_nonneg_right hm_gt.le (pow_nonneg hc.le (k+1))
     linarith
   have hmk:0≤(m:ℝ)^k:=by positivity
   calc 2^k*(m:ℝ)^k*(Nat.factorial (k+1):ℝ)
       = (2^k*(Nat.factorial (k+1):ℝ))*(m:ℝ)^k:=by ring
     _≤(c^(k+1)*(m:ℝ))*(m:ℝ)^k:=mul_le_mul_of_nonneg_right h1 hmk
     _=c^(k+1)*((m:ℝ)^k*(m:ℝ)):=by ring
 linarith
private lemma log_le_two_sqrt (x:ℝ) (hx:0<x):log x≤2*Real.sqrt x:=by
 have hs_pos:0<Real.sqrt x:=sqrt_pos.mpr hx
 have h1:log (Real.sqrt x)≤Real.sqrt x-1:=log_le_sub_one_of_pos hs_pos
 have h2:log x=2*log (Real.sqrt x):=by
   conv_lhs=>rw [← sq_sqrt hx.le]
   rw [log_pow];norm_num
 linarith
private lemma disc_jacobi_hyp (p:ℕ) (hp:p.Prime) (hp300:300<p) (σ:ℤ) (hσ:σ=(p:ℤ)∨σ=-(p:ℤ)) : 0<(p:ℤ)^2-4*σ∧((p:ℤ)^2-4*σ) % 4=1 ∧p≠2∧((p:ℤ)∣(p:ℤ)^2-4*σ)∧¬ ((p:ℤ)^2∣(p:ℤ)^2-4*σ):=by
 have hpZ:(300:ℤ)<(p:ℤ):=by exact_mod_cast hp300
 have hp_odd:p % 2=1:=hp.eq_two_or_odd.resolve_left (by omega)
 refine ⟨?_,?_,by omega,?_,?_⟩
 · rcases hσ with rfl | rfl <;> nlinarith
 · have hmod:((p:ℤ)^2) % 4=1:=by
     have hk:p=2*(p/2)+1:=by omega
     have hkz:(p:ℤ)=2*((p/2:ℕ):ℤ)+1:=by exact_mod_cast hk
     have hsq:(p:ℤ)^2=4*(((p/2:ℕ):ℤ)^2+((p/2:ℕ):ℤ))+1:=by rw [hkz];ring
     rw [hsq];omega
   omega
 · rcases hσ with rfl | rfl
   · exact ⟨(p:ℤ)-4,by ring⟩
   · exact ⟨(p:ℤ)+4,by ring⟩
 · intro hdiv
   have h4:(p:ℤ)^2∣4*σ:=by
     have:=dvd_sub dvd_rfl hdiv
     simpa using this
   rcases hσ with rfl | rfl
   · have hp4:(p:ℤ)∣4:=by
       have h1:(p:ℤ)*(p:ℤ)∣(p:ℤ)*4:=by simpa [sq,mul_comm] using h4
       exact (mul_dvd_mul_iff_left (by omega:(p:ℤ)≠0)).mp h1
     have:=Int.le_of_dvd (by norm_num) hp4;omega
   · have hp4:(p:ℤ)∣4:=by
       have h4':(p:ℤ)^2∣-(4*(p:ℤ)):=by simpa [mul_neg] using h4
       have h4'':(p:ℤ)^2∣4*(p:ℤ):=dvd_neg.mp h4'
       have h1:(p:ℤ)*(p:ℤ)∣(p:ℤ)*4:=by simpa [sq,mul_comm] using h4''
       exact (mul_dvd_mul_iff_left (by omega:(p:ℤ)≠0)).mp h1
     have:=Int.le_of_dvd (by norm_num) hp4;omega
private lemma single_form_sieve_approx (cMoebius C_err:ℝ) (hCerr_pos:0<C_err) (badPred:∀ r,(ZMod r × ZMod r × ZMod r × ZMod r)→Prop) (hsl2_card:∀ (r:ℕ) [Fact r.Prime],(SL2Mod r).card=r*(r^2-1)) (h_sl2_count:∀ (R C_small D:ℕ),1≤C_small→C_small≤R→Squarefree D→D≤R → ∀ g0:ZMod D × ZMod D × ZMod D × ZMod D,g0.1*g0.2.2.2-g0.2.1*g0.2.2.1=1 →
       let U:Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
           (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
       let Cong:=U.filter (fun acd =>(acd.1:ZMod D)=g0.1 ∧(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod D)=g0.2.1 ∧(acd.2.1:ZMod D)=g0.2.2.1 ∧(acd.2.2:ZMod D)=g0.2.2.2)
       |(Cong.card:ℝ) - (8*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))| ≤
       C_err*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)))
   (R C_small z:ℕ) (hC_ge1:1≤C_small) (hC_le_R:C_small≤R) (hz_sq_le_R:z^2≤R)
   (Pset:Finset ℕ) (d1 d2:ℕ)
   (hd1:d1∈(Icc 1 z).filter (fun d=>Squarefree d∧∀ r∈d.primeFactors,r∈Pset))
   (hd2:d2∈(Icc 1 z).filter (fun d=>Squarefree d∧∀ r∈d.primeFactors,r∈Pset)) :
   let D:=Nat.lcm d1 d2
   let g:ℕ→ℝ:=fun r=>(badCount badPred r:ℝ)/((r:ℝ)*((r:ℝ)^2-1))
   let U:Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
       (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
   let Bad:ℕ→Finset (ℤ × ℤ × ℤ):=fun r =>
     letI:=Classical.decPred (badPred r)
     U.filter (fun acd=>badPred r ((acd.1:ZMod r),(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod r),(acd.2.1:ZMod r),(acd.2.2:ZMod r)))
   let BadD:=U.filter (fun x=>∀ r∈D.primeFactors,x∈Bad r)
   let Y:ℝ:=8*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))
   |((BadD.card:ℝ))-(∏ r∈D.primeFactors,g r)*Y| ≤ (D:ℝ)^3*(C_err*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ))):=by
 classical
 intro D g U Bad BadD Y
 have hd1_sf:=(mem_filter.mp hd1).2.1
 have hd2_sf:=(mem_filter.mp hd2).2.1
 have hD_sf:Squarefree D:=squarefree_lcm_of_squarefree d1 d2 hd1_sf hd2_sf
 have:NeZero D:=⟨hD_sf.ne_zero⟩
 have hD_le_R:D≤R:=by
   have h1:d1≤z:=(mem_Icc.mp (mem_filter.mp hd1).1).2
   have h2:d2≤z:=(mem_Icc.mp (mem_filter.mp hd2).1).2
   have h3:D≤d1*d2:=Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hd1_sf.ne_zero) (Nat.pos_of_ne_zero hd2_sf.ne_zero)) (Nat.lcm_dvd_mul d1 d2)
   nlinarith
 have hBadD_card:=card_badD_eq_sum_congSL2 badPred R C_small D hD_sf
 dsimp only at hBadD_card
 have hBadMod_card:=card_badModD_eq_prod badPred D hD_sf
 have hprod_eq:(BadModD badPred D).card*(Y/(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))) =(∏ r∈D.primeFactors,g r)*Y:=by
   rw [hBadMod_card,Nat.cast_prod];dsimp only [g];rw [prod_div_distrib];ring
 have hBadMod_le:((BadModD badPred D).card:ℝ)≤(D:ℝ)^3:=by
   rw [hBadMod_card,Nat.cast_prod]
   have hD_prod:(D:ℝ)^3=∏ r∈D.primeFactors,(r:ℝ)^3:=by
     have h1:∏ r∈D.primeFactors,r=D:=Nat.prod_primeFactors_of_squarefree hD_sf
     conv_lhs=>rw [← h1]
     rw [Nat.cast_prod,prod_pow]
   rw [hD_prod]
   refine prod_le_prod (fun _ _=>Nat.cast_nonneg _) fun r hr=>?_
   have hrp:r.Prime:=Nat.prime_of_mem_primeFactors hr
   have:Fact r.Prime:=⟨hrp⟩
   have:NeZero r:=⟨hrp.ne_zero⟩
   have hle:badCount badPred r≤(SL2Mod r).card:=by
     simp only [badCount,hrp.pos,↓reduceDIte];exact card_filter_le _ _
   rw [hsl2_card r] at hle
   have hleR:(badCount badPred r:ℝ)≤(r:ℝ)*((r:ℝ)^2-1):=by
     have hcast:((r*(r^2-1):ℕ):ℝ)=(r:ℝ)*((r:ℝ)^2-1):=by rw [Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow 2 r hrp.pos),Nat.cast_pow,Nat.cast_one]
     rw [← hcast];exact_mod_cast hle
   have hr_pos:(0:ℝ)<(r:ℝ):=by exact_mod_cast hrp.pos
   nlinarith
 have hsum_cast:((BadD.card:ℝ)) =∑ g0∈BadModD badPred D,((U.filter (fun acd =>(acd.1:ZMod D)=g0.1 ∧(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod D)=g0.2.1 ∧(acd.2.1:ZMod D)=g0.2.2.1 ∧(acd.2.2:ZMod D)=g0.2.2.2)).card:ℝ):=by
   have hEq:BadD.card=∑ g0∈BadModD badPred D,(U.filter (fun acd =>(acd.1:ZMod D)=g0.1 ∧(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod D)=g0.2.1 ∧(acd.2.1:ZMod D)=g0.2.2.1 ∧(acd.2.2:ZMod D)=g0.2.2.2)).card:=hBadD_card
   rw [hEq];push_cast;rfl
 rw [hsum_cast,← hprod_eq]
 have hconst:((BadModD badPred D).card:ℝ)*(Y/(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))) =∑ _g0∈BadModD badPred D,(Y/(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))):=by rw [sum_const,nsmul_eq_mul]
 rw [hconst,← sum_sub_distrib]
 calc |∑ g0∈BadModD badPred D,_|
     ≤ ∑ g0∈BadModD badPred D,|_|:=abs_sum_le_sum_abs _ _
   _≤∑ _g0∈BadModD badPred D,(C_err*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ))):=by
       refine sum_le_sum fun g0 hg0=>?_
       have hg0_sl:g0.1*g0.2.2.2-g0.2.1*g0.2.2.1=1 :=(mem_filter.mp (mem_filter.mp hg0).1).2
       exact h_sl2_count R C_small D hC_ge1 hC_le_R hD_sf hD_le_R g0 hg0_sl
   _=((BadModD badPred D).card:ℝ) *(C_err*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ))):=by rw [sum_const,nsmul_eq_mul]
   _≤(D:ℝ)^3*(C_err*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ))) :=mul_le_mul_of_nonneg_right hBadMod_le (by positivity)
private lemma single_form_err_sum_bound (K:ℕ) (hK:0<K) (C_err:ℝ) (hCerr_pos:0<C_err) (m X R C_small z:ℕ) (Pset:Finset ℕ) (hm_big:1000000≤ m) (hX_pos:(0:ℝ)<(X:ℝ)) (hX_ge1:(1:ℝ)≤(X:ℝ)) (hz_ge1:1≤z) (hz_ub:(z:ℝ)≤(X:ℝ)^((1:ℝ)/2000)) (hR_ub:(R:ℝ)≤2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2)) (hR_div_C:(R:ℝ)/(C_small:ℝ)≤2*((m:ℝ)+1)^10) (hm16:((m:ℝ)+1)^16≤(X:ℝ)^((1:ℝ)/100)) :
   let Divs:=(Icc 1 z).filter (fun d=>Squarefree d∧∀ r∈d.primeFactors,r∈Pset)
   let Err:ℕ→ℝ:=fun D =>
     (D:ℝ)^3*(C_err*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)))
   ∑ d1∈Divs,∑ d2∈Divs,Err (Nat.lcm d1 d2) ≤ (2*C_err*(2*(K:ℝ))^((31:ℝ)/16))*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
 intro Divs Err
 let C_e:ℝ:=2*C_err*(2*(K:ℝ))^((31:ℝ)/16)
 have hDivs_card:(Divs.card:ℝ)≤(z:ℝ):=by
   have h1:Divs.card≤(Icc 1 z).card:=card_filter_le _ _
   rw [Nat.card_Icc] at h1
   exact_mod_cast (show Divs.card≤z by omega)
 have hterm_le:∀ d1∈Divs,∀ d2∈Divs,Err (Nat.lcm d1 d2)≤2*C_err*(z:ℝ)^((25:ℝ)/4) *(R:ℝ)^((31:ℝ)/16)*((m:ℝ)+1)^10:=by
   intro d1 hd1 d2 hd2
   have h1:d1≤z:=(mem_Icc.mp (mem_filter.mp hd1).1).2
   have h2:d2≤z:=(mem_Icc.mp (mem_filter.mp hd2).1).2
   have hd1_pos:0<d1:=(mem_Icc.mp (mem_filter.mp hd1).1).1
   have hd2_pos:0<d2:=(mem_Icc.mp (mem_filter.mp hd2).1).1
   have hD_le:(Nat.lcm d1 d2:ℝ)≤(z:ℝ)^2:=by
     have hle:Nat.lcm d1 d2≤d1*d2:=Nat.le_of_dvd (Nat.mul_pos hd1_pos hd2_pos) (Nat.lcm_dvd_mul d1 d2)
     have hle2:Nat.lcm d1 d2≤z^2:=by nlinarith
     exact_mod_cast hle2
   have hD_pos:(0:ℝ)<(Nat.lcm d1 d2:ℝ):=by
     exact_mod_cast Nat.lcm_pos hd1_pos hd2_pos
   have hD_pow:(Nat.lcm d1 d2:ℝ)^3*(Nat.lcm d1 d2:ℝ)^((1:ℝ)/8)≤(z:ℝ)^((25:ℝ)/4):=by
     have hcomb:(Nat.lcm d1 d2:ℝ)^3*(Nat.lcm d1 d2:ℝ)^((1:ℝ)/8) =(Nat.lcm d1 d2:ℝ)^((25:ℝ)/8):=by rw [← rpow_natCast,← rpow_add hD_pos];norm_num
     rw [hcomb]
     calc (Nat.lcm d1 d2:ℝ)^((25:ℝ)/8)
         ≤ ((z:ℝ)^2)^((25:ℝ)/8):=rpow_le_rpow hD_pos.le hD_le (by norm_num)
       _=(z:ℝ)^((25:ℝ)/4):=by rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg z)];norm_num
   dsimp only [Err]
   calc (Nat.lcm d1 d2:ℝ)^3*(C_err*(R:ℝ)^((31:ℝ)/16) *
           (Nat.lcm d1 d2:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)))
       = C_err*((Nat.lcm d1 d2:ℝ)^3*(Nat.lcm d1 d2:ℝ)^((1:ℝ)/8)) *(R:ℝ)^((31:ℝ)/16)*((R:ℝ)/(C_small:ℝ)):=by ring
     _≤C_err*(z:ℝ)^((25:ℝ)/4)*(R:ℝ)^((31:ℝ)/16)*(2*((m:ℝ)+1)^10):=by
         have ha:=mul_le_mul_of_nonneg_left hD_pow hCerr_pos.le
         have hb:=mul_le_mul_of_nonneg_right ha (by positivity:0≤(R:ℝ)^((31:ℝ)/16))
         exact mul_le_mul hb hR_div_C (by positivity) (by positivity)
     _=2*C_err*(z:ℝ)^((25:ℝ)/4)*(R:ℝ)^((31:ℝ)/16)*((m:ℝ)+1)^10:=by ring
 have hsum_ub:∑ d1∈Divs,∑ d2∈Divs,Err (Nat.lcm d1 d2) ≤ 2*C_err*(z:ℝ)^((33:ℝ)/4)*(R:ℝ)^((31:ℝ)/16)*((m:ℝ)+1)^10:=by
   have hz_pos:(0:ℝ)<(z:ℝ):=by exact_mod_cast hz_ge1
   calc ∑ d1∈Divs,∑ d2∈Divs,Err (Nat.lcm d1 d2)
       ≤ ∑ _d1∈Divs,∑ _d2∈Divs,(2*C_err*(z:ℝ)^((25:ℝ)/4) *(R:ℝ)^((31:ℝ)/16)*((m:ℝ)+1)^10) :=sum_le_sum fun d1 hd1=>sum_le_sum fun d2 hd2=>hterm_le d1 hd1 d2 hd2
     _=(Divs.card:ℝ)*((Divs.card:ℝ)*(2*C_err*(z:ℝ)^((25:ℝ)/4) *(R:ℝ)^((31:ℝ)/16)*((m:ℝ)+1)^10)):=by simp only [sum_const,nsmul_eq_mul]
     _≤(z:ℝ)*((z:ℝ)*(2*C_err*(z:ℝ)^((25:ℝ)/4) *(R:ℝ)^((31:ℝ)/16)*((m:ℝ)+1)^10)):=by
         have h1:=mul_le_mul_of_nonneg_right hDivs_card (by positivity : 0≤2*C_err*(z:ℝ)^((25:ℝ)/4)*(R:ℝ)^((31:ℝ)/16)*((m:ℝ)+1)^10)
         exact mul_le_mul hDivs_card h1 (by positivity) (Nat.cast_nonneg z)
     _=2*C_err*((z:ℝ)^2*(z:ℝ)^((25:ℝ)/4)) *(R:ℝ)^((31:ℝ)/16)*((m:ℝ)+1)^10:=by ring
     _=2*C_err*(z:ℝ)^((33:ℝ)/4)*(R:ℝ)^((31:ℝ)/16)*((m:ℝ)+1)^10:=by congr 3;rw [← rpow_natCast,← rpow_add hz_pos];norm_num
 have hz_pow:(z:ℝ)^((33:ℝ)/4)≤(X:ℝ)^((1:ℝ)/200):=by
   calc (z:ℝ)^((33:ℝ)/4)
       ≤ ((X:ℝ)^((1:ℝ)/2000))^((33:ℝ)/4) :=rpow_le_rpow (Nat.cast_nonneg z) hz_ub (by norm_num)
     _=(X:ℝ)^((33:ℝ)/8000):=by rw [← rpow_mul hX_pos.le];norm_num
     _≤(X:ℝ)^((1:ℝ)/200):=rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
 have hR_pow:(R:ℝ)^((31:ℝ)/16)≤(2*(K:ℝ))^((31:ℝ)/16)*(X:ℝ)^((31:ℝ)/32):=by
   calc (R:ℝ)^((31:ℝ)/16)
       ≤ (2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2))^((31:ℝ)/16) :=rpow_le_rpow (Nat.cast_nonneg R) hR_ub (by norm_num)
     _=(2*(K:ℝ))^((31:ℝ)/16)*((X:ℝ)^((1:ℝ)/2))^((31:ℝ)/16) :=mul_rpow (by positivity) (by positivity)
     _=(2*(K:ℝ))^((31:ℝ)/16)*(X:ℝ)^((31:ℝ)/32):=by rw [← rpow_mul hX_pos.le];norm_num
 have hX_comb:(X:ℝ)^((1:ℝ)/200)*(X:ℝ)^((31:ℝ)/32)≤(X:ℝ)^((99:ℝ)/100):=by
   rw [← rpow_add hX_pos]
   exact rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
 have hX_final:(X:ℝ)^((99:ℝ)/100)*((m:ℝ)+1)^10 ≤ (X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
   have hlog_ge1:(1:ℝ)≤log ((m:ℝ)+2):=by
     have he:Real.exp 1≤(m:ℝ)+2:=by
       have:Real.exp 1<3:=Real.exp_one_lt_d9.trans (by norm_num)
       have:(3:ℝ)≤(m:ℝ)+2:=by exact_mod_cast (by omega:3≤ m+2)
       linarith
     calc (1:ℝ)=log (Real.exp 1):=(log_exp 1).symm
       _≤log ((m:ℝ)+2):=log_le_log (exp_pos 1) he
   rw [le_div_iff₀ (by positivity:(0:ℝ)<((m:ℝ)+1)^6)]
   have hpow16:((m:ℝ)+1)^10*((m:ℝ)+1)^6=((m:ℝ)+1)^16:=by ring
   calc (X:ℝ)^((99:ℝ)/100)*((m:ℝ)+1)^10*((m:ℝ)+1)^6
       = (X:ℝ)^((99:ℝ)/100)*((m:ℝ)+1)^16:=by rw [mul_assoc,hpow16]
     _≤(X:ℝ)^((99:ℝ)/100)*(X:ℝ)^((1:ℝ)/100) :=mul_le_mul_of_nonneg_left hm16 (by positivity)
     _=(X:ℝ):=by rw [← rpow_add hX_pos];norm_num
     _≤(X:ℝ)*log ((m:ℝ)+2):=le_mul_of_one_le_right hX_pos.le hlog_ge1
 calc ∑ d1∈Divs,∑ d2∈Divs,Err (Nat.lcm d1 d2)
     ≤ 2*C_err*(z:ℝ)^((33:ℝ)/4)*(R:ℝ)^((31:ℝ)/16)*((m:ℝ)+1)^10:=hsum_ub
   _≤2*C_err*(X:ℝ)^((1:ℝ)/200) *((2*(K:ℝ))^((31:ℝ)/16)*(X:ℝ)^((31:ℝ)/32))*((m:ℝ)+1)^10:=by
       have ha:=mul_le_mul_of_nonneg_left hz_pow (by positivity:0≤2*C_err)
       have hb:=mul_le_mul ha hR_pow (by positivity) (by positivity)
       exact mul_le_mul_of_nonneg_right hb (by positivity)
   _=C_e*((X:ℝ)^((1:ℝ)/200)*(X:ℝ)^((31:ℝ)/32))*((m:ℝ)+1)^10:=by dsimp only [C_e];ring
   _≤C_e*(X:ℝ)^((99:ℝ)/100)*((m:ℝ)+1)^10:=by
       have ha:=mul_le_mul_of_nonneg_left hX_comb (by positivity:0≤C_e)
       exact mul_le_mul_of_nonneg_right ha (by positivity)
   _=C_e*((X:ℝ)^((99:ℝ)/100)*((m:ℝ)+1)^10):=by ring
   _≤C_e*((X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6) :=mul_le_mul_of_nonneg_left hX_final (by positivity)
   _=C_e*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by ring
private lemma log_floor_rpow_lb (m:ℕ) (hm_big:1000000≤ m) :
   let X:ℕ:=2^m
   let z:ℕ:=Nat.floor ((X:ℝ)^((1:ℝ)/2000))
   let y:ℕ:=Nat.floor ((z:ℝ)^((1:ℝ)/60))
   ((m:ℝ)+1)/2000000≤log (y:ℝ):=by
 intro X z y
 have hlog2:(1/2:ℝ)<log 2:=by linarith [Real.log_two_gt_d9]
 have hz_lb:(2:ℝ)^((m:ℝ)/4000)≤(z:ℝ):=by
   have hhalf:(X:ℝ)^((1:ℝ)/2000)-1<(z:ℝ):=Nat.sub_one_lt_floor _
   have hXeq:(X:ℝ)^((1:ℝ)/2000)=(2:ℝ)^((m:ℝ)/2000):=by dsimp only [X];rw [Nat.cast_pow,Nat.cast_ofNat,← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;ring
   have h2_ge2:(2:ℝ)≤(2:ℝ)^((m:ℝ)/4000):=by
     calc (2:ℝ)=(2:ℝ)^(1:ℝ):=(rpow_one 2).symm
       _≤(2:ℝ)^((m:ℝ)/4000):=rpow_le_rpow_of_exponent_le (by norm_num) (by
           have:(4000:ℝ)≤(m:ℝ):=by exact_mod_cast (by omega:4000≤ m)
           linarith)
   have hsq_eq:(2:ℝ)^((m:ℝ)/2000)=((2:ℝ)^((m:ℝ)/4000))*((2:ℝ)^((m:ℝ)/4000)):=by rw [← rpow_add (by norm_num:(0:ℝ)<2)];congr 1;ring
   nlinarith only [hhalf,hXeq,h2_ge2,hsq_eq]
 have hy_lb:(2:ℝ)^((m:ℝ)/480000)≤(y:ℝ):=by
   have hhalf:(z:ℝ)^((1:ℝ)/60)-1<(y:ℝ):=Nat.sub_one_lt_floor _
   have hpow:(2:ℝ)^((m:ℝ)/240000)≤(z:ℝ)^((1:ℝ)/60):=by
     have h1:=rpow_le_rpow (by positivity) hz_lb (by norm_num:(0:ℝ)≤1/60)
     rw [← rpow_mul (by norm_num:(0:ℝ)≤2)] at h1
     convert h1 using 2;ring
   have h2_ge2:(2:ℝ)≤(2:ℝ)^((m:ℝ)/480000):=by
     calc (2:ℝ)=(2:ℝ)^(1:ℝ):=(rpow_one 2).symm
       _≤(2:ℝ)^((m:ℝ)/480000):=rpow_le_rpow_of_exponent_le (by norm_num) (by
           have:(480000:ℝ)≤(m:ℝ):=by exact_mod_cast (by omega:480000≤ m)
           linarith)
   have hsq_eq:(2:ℝ)^((m:ℝ)/240000) =((2:ℝ)^((m:ℝ)/480000))*((2:ℝ)^((m:ℝ)/480000)):=by rw [← rpow_add (by norm_num:(0:ℝ)<2)];congr 1;ring
   nlinarith only [hhalf,hpow,h2_ge2,hsq_eq]
 have hlog_ge:((m:ℝ)/480000)*log 2≤log (y:ℝ):=by
   have:=log_le_log (by positivity) hy_lb
   rwa [log_rpow (by norm_num:(0:ℝ)<2)] at this
 have hm1R:(1:ℝ)≤(m:ℝ):=by exact_mod_cast (by omega:1≤ m)
 nlinarith only [hlog_ge,hlog2,hm1R]
open Classical in
lemma single_form_sieve_bound (p:ℕ) (hp:p.Prime) (hp300:300<p) (σ:ℤ) (hσ:σ=(p:ℤ)∨σ=-(p:ℤ)) (K:ℕ) (hK:0<K) (cMoebius C_err:ℝ) (hcM_pos:0< cMoebius) (hcM_le:cMoebius≤2) (hCerr_pos:0<C_err) (badPred:∀ r,(ZMod r × ZMod r × ZMod r × ZMod r)→Prop) (hsl2_card:∀ (r:ℕ) [Fact r.Prime],(SL2Mod r).card=r*(r^2-1)) (h_loc:∀ (r:ℕ) [Fact r.Prime],10*p^2<r →
     let g:=(badCount badPred r:ℝ)/((SL2Mod r).card:ℝ)
     |g-(6+2*(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ) +(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ))/(r:ℝ)|≤25/(r:ℝ)^2 ∧
     2/(r:ℝ)≤g∧g≤10/(r:ℝ))
   (h_sl2_count:∀ (R C_small D:ℕ),1≤C_small→C_small≤R→Squarefree D→D≤R → ∀ g0:ZMod D × ZMod D × ZMod D × ZMod D,g0.1*g0.2.2.2-g0.2.1*g0.2.2.1=1 →
       let U:Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
           (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
       let Cong:=U.filter (fun acd =>(acd.1:ZMod D)=g0.1 ∧(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod D)=g0.2.1 ∧(acd.2.1:ZMod D)=g0.2.2.1 ∧(acd.2.2:ZMod D)=g0.2.2.2)
       |(Cong.card:ℝ) - (8*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))| ≤
       C_err*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)))
   (h_mert_inv:∃ C:ℝ,∀ y:ℕ,3≤y → log (log (y:ℝ))-C≤∑ r∈(Icc 1 y).filter Nat.Prime,(1:ℝ)/(r:ℝ))
   (h_jac:∀ (D:ℤ),0<D→D % 4=1→p≠2→(p:ℤ)∣D→¬ ((p:ℤ)^2∣D) → ∃ C:ℝ,∀ y:ℕ,2≤y →
       |∑ r∈(Icc 1 y).filter Nat.Prime,(jacobiSym D r:ℝ)/(r:ℝ)|≤C)
   (h_rankin:∀ (r0:ℕ) (h:ℕ→ℝ),(∀ r,r.Prime→ r0<r→0≤h r) → (∀ r,r.Prime→ r0<r→h r≤10/(r:ℝ)) → ∃ Z0:ℕ,∀ z:ℕ,Z0≤z →
       let y:=Nat.floor ((z:ℝ)^((1:ℝ)/60))
       let Pset:=(Ioc r0 z).filter Nat.Prime
       let Py:=(Ioc r0 y).filter Nat.Prime
       (1/2:ℝ)*∏ r∈Py,(1+h r) ≤ ∑ l∈(Icc 1 z).filter (fun l=>Squarefree l∧∀ r∈l.primeFactors,r∈Pset),∏ r∈l.primeFactors,h r) :
   ∃ (Nf:ℕ) (Cf:ℝ),0<Cf∧∀ m:ℕ,Nf≤ m →
     let X:ℕ:=2^m
     let R:ℕ:=K*(Nat.sqrt X+1)
     let C_small:ℕ:=R/(m+1)^10
     let z:ℕ:=Nat.floor ((X:ℝ)^((1:ℝ)/2000))
     let Pset:=(Ioc (10*p^2) z).filter Nat.Prime
     let U:Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
         (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
     let Sieved:=U.filter (fun acd=>∀ r∈Pset,¬ badPred r ((acd.1:ZMod r),(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod r),(acd.2.1:ZMod r),(acd.2.2:ZMod r)))
     (Sieved.card:ℝ)≤Cf*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
 classical
 let g:ℕ→ℝ:=fun r=>(badCount badPred r:ℝ)/((r:ℝ)*((r:ℝ)^2-1))
 have hg_loc:∀ r:ℕ,r.Prime→10*p^2<r →
     |g r-(6+2*(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ) +(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ))/(r:ℝ)|≤25/(r:ℝ)^2 ∧
     2/(r:ℝ)≤g r∧g r≤10/(r:ℝ):=by
   intro r hr hgt
   have:Fact r.Prime:=⟨hr⟩
   have hcard:=hsl2_card r
   have hcast:((SL2Mod r).card:ℝ)=(r:ℝ)*((r:ℝ)^2-1):=by rw [hcard,Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow 2 r hr.pos),Nat.cast_pow,Nat.cast_one]
   have hl:=h_loc r hgt
   dsimp only at hl;rw [hcast] at hl;exact hl
 have hdj1:=disc_jacobi_hyp p hp hp300 σ hσ
 have hdj2:=disc_jacobi_hyp p hp hp300 (-σ) (by rcases hσ with rfl | rfl <;> simp)
 have hjac1:=h_jac _ hdj1.1 hdj1.2.1 hdj1.2.2.1 hdj1.2.2.2.1 hdj1.2.2.2.2
 have hjac2:∃ C:ℝ,∀ y:ℕ,2≤y →
     |∑ r∈(Icc 1 y).filter Nat.Prime,(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ)/(r:ℝ)|≤C:=by
   have h:=h_jac _ hdj2.1 hdj2.2.1 hdj2.2.2.1 hdj2.2.2.2.1 hdj2.2.2.2.2
   simpa [sub_neg_eq_add] using h
 obtain ⟨Z0,cG,hcG_pos,hG_lb⟩:=selberg_G_lower_bound p hp hp300 σ hσ g hg_loc
   h_mert_inv hjac1 hjac2 h_rankin
 obtain ⟨M_L,hM_L⟩:=pow_le_two_pow_div 11 ((1:ℝ)/2) (by norm_num)
 obtain ⟨M_err,hM_err⟩:=pow_le_two_pow_div 16 ((1:ℝ)/100) (by norm_num)
 let M_Z0:ℕ:=2000*(Z0+2)
 let Nf:ℕ:=max (max (max M_L M_err) M_Z0) 1000000
 let C_main:ℝ:=704*(K:ℝ)^2/(cG*(1/(2000000:ℝ))^6)
 let C_e:ℝ:=2*C_err*(2*(K:ℝ))^((31:ℝ)/16)
 refine ⟨Nf,C_main+C_e,by positivity,?_⟩
 intro m hm;dsimp only
 set X:ℕ:=2^m
 set R:ℕ:=K*(Nat.sqrt X+1)
 set L:ℕ:=(m+1)^10
 set C_small:ℕ:=R/L
 set z:ℕ:=Nat.floor ((X:ℝ)^((1:ℝ)/2000))
 set Pset:=(Ioc (10*p^2) z).filter Nat.Prime
 set Divs:=(Icc 1 z).filter (fun d=>Squarefree d∧∀ r∈d.primeFactors,r∈Pset)
 set U:Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
     (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
 have hm_L:M_L≤ m:=((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hm)
 have hm_err:M_err≤ m:=((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hm)
 have hm_Z0:M_Z0≤ m:=(le_max_right _ _).trans ((le_max_left _ _).trans hm)
 have hm_big:1000000≤ m:=(le_max_right _ _).trans hm
 have hX_pos:(0:ℝ)<(X:ℝ):=by positivity
 have hX_ge1:(1:ℝ)≤(X:ℝ):=by exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
 have hsqrt_lb:(X:ℝ)^((1:ℝ)/2)≤(Nat.sqrt X+1:ℝ):=by
   have hsq:X<(Nat.sqrt X+1)^2:=by simpa [sq] using Nat.lt_succ_sqrt X
   have hsqR:(X:ℝ)≤((Nat.sqrt X+1:ℝ))^2:=by exact_mod_cast hsq.le
   calc (X:ℝ)^((1:ℝ)/2)≤(((Nat.sqrt X+1:ℝ))^2)^((1:ℝ)/2) :=
         rpow_le_rpow hX_pos.le hsqR (by norm_num)
     _=(Nat.sqrt X+1:ℝ):=by rw [← rpow_natCast,← rpow_mul (by positivity)];norm_num
 have hsqrt_ub:(Nat.sqrt X+1:ℝ)≤2*(X:ℝ)^((1:ℝ)/2):=by
   have hsq:(Nat.sqrt X)^2≤X:=by simpa [sq] using Nat.sqrt_le X
   have hsqR:((Nat.sqrt X:ℝ))^2≤(X:ℝ):=by exact_mod_cast hsq
   have h1:(Nat.sqrt X:ℝ)≤(X:ℝ)^((1:ℝ)/2):=by
     calc (Nat.sqrt X:ℝ)=(((Nat.sqrt X:ℝ))^2)^((1:ℝ)/2):=by
           rw [← rpow_natCast,← rpow_mul (by positivity)];norm_num
       _≤(X:ℝ)^((1:ℝ)/2):=rpow_le_rpow (by positivity) hsqR (by norm_num)
   have h2:(1:ℝ)≤(X:ℝ)^((1:ℝ)/2):=one_le_rpow hX_ge1 (by norm_num)
   linarith only [h1,h2]
 have hR_lb:(X:ℝ)^((1:ℝ)/2)≤(R:ℝ):=by
   have hK1:(1:ℝ)≤(K:ℝ):=by exact_mod_cast hK
   have hReq:(R:ℝ)=(K:ℝ)*(Nat.sqrt X+1:ℝ):=by dsimp only [R];push_cast;ring
   have h1:1*(X:ℝ)^((1:ℝ)/2)≤(K:ℝ)*(Nat.sqrt X+1:ℝ) :=mul_le_mul hK1 hsqrt_lb (by positivity) (by positivity)
   linarith only [hReq,h1]
 have hR_ub:(R:ℝ)≤2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2):=by
   have hReq:(R:ℝ)=(K:ℝ)*(Nat.sqrt X+1:ℝ):=by dsimp only [R];push_cast;ring
   have h1:=mul_le_mul_of_nonneg_left hsqrt_ub (Nat.cast_nonneg K)
   linarith only [hReq,h1]
 have hR_sq_ub:(R:ℝ)^2≤4*(K:ℝ)^2*(X:ℝ):=by
   have h1:(R:ℝ)^2≤(2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2))^2 :=pow_le_pow_left₀ (Nat.cast_nonneg R) hR_ub 2
   have h2:((X:ℝ)^((1:ℝ)/2))^2=(X:ℝ):=by rw [sq,← rpow_add hX_pos];norm_num
   have h3:(2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2))^2=4*(K:ℝ)^2*((X:ℝ)^((1:ℝ)/2))^2:=by ring
   rw [h3,h2] at h1;exact h1
 have h2L_le_R:2*L≤R:=by
   have h1:((m:ℝ)+1)^11≤(X:ℝ)^((1:ℝ)/2):=hM_L m hm_L
   have h2:((2*L:ℕ):ℝ)≤((m:ℝ)+1)^11:=by
     have hm2:(2:ℝ)≤(m:ℝ)+1:=by exact_mod_cast (by omega:2≤ m+1)
     have hLcast:((2*L:ℕ):ℝ)=2*((m:ℝ)+1)^10:=by dsimp only [L];push_cast;ring
     rw [hLcast,pow_succ]
     have hnn:0≤((m:ℝ)+1)^10:=by positivity
     nlinarith only [hm2,hnn]
   exact_mod_cast (h2.trans (h1.trans hR_lb))
 have hL_pos:0<L:=by positivity
 have hC_ge1:1≤C_small:=by dsimp only [C_small];exact Nat.div_pos (by omega) hL_pos
 have hC_le_R:C_small≤R:=Nat.div_le_self R L
 have hR_div_C:(R:ℝ)/(C_small:ℝ)≤2*((m:ℝ)+1)^10:=by
   have h1:R<L*(C_small+1):=by
     have e1:=Nat.div_add_mod R L
     have e2:=Nat.mod_lt R hL_pos
     dsimp only [C_small] at *;nlinarith only [e1,e2]
   have h2:R≤2*L*C_small:=by nlinarith only [h1,hC_ge1]
   have h2R:(R:ℝ)≤2*((m:ℝ)+1)^10*(C_small:ℝ):=by
     have hL:(L:ℝ)=((m:ℝ)+1)^10:=by dsimp only [L];push_cast;ring
     have hcast:(R:ℝ)≤2*(L:ℝ)*(C_small:ℝ):=by exact_mod_cast h2
     rw [hL] at hcast;exact hcast
   exact (div_le_iff₀ (by positivity:(0:ℝ)<(C_small:ℝ))).mpr h2R
 have hlog_RC:log ((R:ℝ)/(C_small:ℝ))≤11*log ((m:ℝ)+2):=by
   have h1:2*((m:ℝ)+1)^10≤((m:ℝ)+2)^11:=by
     have ha:(2:ℝ)≤(m:ℝ)+2:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
     have hb:((m:ℝ)+1)^10≤((m:ℝ)+2)^10 :=pow_le_pow_left₀ (by positivity) (by linarith) 10
     rw [pow_succ];nlinarith only [ha,hb,pow_nonneg (by positivity:(0:ℝ)≤(m:ℝ)+1) 10]
   calc log ((R:ℝ)/(C_small:ℝ))
       ≤ log (((m:ℝ)+2)^11):=log_le_log (by positivity) (hR_div_C.trans h1)
     _=11*log ((m:ℝ)+2):=by rw [log_pow];norm_num
 have hz_ub:(z:ℝ)≤(X:ℝ)^((1:ℝ)/2000):=Nat.floor_le (by positivity)
 have hz_pow_ge:(Z0+2:ℝ)≤(X:ℝ)^((1:ℝ)/2000):=by
   have h1:(2:ℝ)^(Z0+2)≤(2:ℝ)^(m/2000) :=pow_le_pow_right₀ (by norm_num) (by omega)
   have h2:(Z0+2:ℝ)≤(2:ℝ)^(Z0+2):=by
     exact_mod_cast (Nat.lt_two_pow_self (n:=Z0+2)).le
   have h3:(2:ℝ)^(m/2000)≤(X:ℝ)^((1:ℝ)/2000):=by
     have hdiv:((m/2000:ℕ):ℝ)≤(m:ℝ)/2000:=by rw [le_div_iff₀ (by norm_num)];exact_mod_cast Nat.div_mul_le_self m 2000
     have hX_eq:(X:ℝ)^((1:ℝ)/2000)=(2:ℝ)^((m:ℝ)/2000):=by dsimp only [X];rw [Nat.cast_pow,Nat.cast_ofNat,← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;ring
     rw [hX_eq,← rpow_natCast]
     exact rpow_le_rpow_of_exponent_le (by norm_num) hdiv
   linarith only [h1,h2,h3]
 have hz_ge_Z0:Z0≤z:=Nat.le_floor (by linarith only [hz_pow_ge])
 have hz_ge1:1≤z:=Nat.le_floor (by linarith only [hz_pow_ge,Nat.cast_nonneg (α:=ℝ) Z0])
 have hz_sq_le_R:z^2≤R:=by
   have h1:((z^2:ℕ):ℝ)≤(X:ℝ)^((1:ℝ)/1000):=by
     rw [Nat.cast_pow]
     calc (z:ℝ)^2≤((X:ℝ)^((1:ℝ)/2000))^2:=pow_le_pow_left₀ (Nat.cast_nonneg z) hz_ub 2
       _=(X:ℝ)^((1:ℝ)/1000):=by rw [sq,← rpow_add hX_pos];norm_num
   have h2:(X:ℝ)^((1:ℝ)/1000)≤(X:ℝ)^((1:ℝ)/2) :=rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
   exact_mod_cast (h1.trans (h2.trans hR_lb))
 let Bad:ℕ→Finset (ℤ × ℤ × ℤ):=fun r =>
   U.filter (fun acd=>badPred r ((acd.1:ZMod r),(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod r),(acd.2.1:ZMod r),(acd.2.2:ZMod r)))
 let Y:ℝ:=8*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))
 let Err:ℕ→ℝ:=fun D =>
   (D:ℝ)^3*(C_err*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)))
 have hY_nn:0≤Y:=by
   have hlog_nn:0≤log ((R:ℝ)/(C_small:ℝ)) :=log_nonneg ((one_le_div (by positivity:(0:ℝ)<(C_small:ℝ))).mpr (by exact_mod_cast hC_le_R))
   positivity
 have happrox:∀ d1∈Divs,∀ d2∈Divs,
     let D:=Nat.lcm d1 d2
     let BadD:=U.filter (fun x=>∀ r∈D.primeFactors,x∈Bad r)
     |((BadD.card:ℝ))-(∏ r∈D.primeFactors,g r)*Y|≤Err D :=
   fun d1 hd1 d2 hd2=>single_form_sieve_approx cMoebius C_err hCerr_pos badPred hsl2_card h_sl2_count
     R C_small z hC_ge1 hC_le_R hz_sq_le_R Pset d1 d2 hd1 hd2
 have hg_pos:∀ r∈Pset,0<g r:=by
   intro r hr
   have hrp:=(mem_filter.mp hr).2
   have hgt:=(mem_Ioc.mp (mem_filter.mp hr).1).1
   have hrpos:(0:ℝ)<(r:ℝ):=by exact_mod_cast hrp.pos
   exact lt_of_lt_of_le (by positivity) (hg_loc r hrp hgt).2.1
 have hg_lt1:∀ r∈Pset,g r<1:=by
   intro r hr
   have hrp:=(mem_filter.mp hr).2
   have hgt:=(mem_Ioc.mp (mem_filter.mp hr).1).1
   have h1:=(hg_loc r hrp hgt).2.2
   have hr10:(10:ℝ)<(r:ℝ):=by exact_mod_cast (show 10<r by nlinarith)
   have h2:10/(r:ℝ)<1:=(div_lt_one (by positivity)).mpr hr10
   linarith only [h1,h2]
 have hsieve:=selberg_upper_bound U z hz_ge1 Pset (fun r hr=>(mem_filter.mp hr).2) Bad
   g hg_pos hg_lt1 Y hY_nn Err (fun D=>by positivity) happrox
 dsimp only at hsieve
 have hSieved_eq:U.filter (fun acd=>∀ r∈Pset,¬ badPred r ((acd.1:ZMod r),(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod r),(acd.2.1:ZMod r),(acd.2.2:ZMod r))) =U.filter (fun x=>∀ r∈Pset,x∉Bad r):=by
   ext acd
   simp only [mem_filter]
   constructor
   · rintro ⟨h1,h2⟩
     exact ⟨h1,fun r hr hmem=>h2 r hr (mem_filter.mp hmem).2⟩
   · rintro ⟨h1,h2⟩
     exact ⟨h1,fun r hr hb=>h2 r hr (mem_filter.mpr ⟨h1,hb⟩)⟩
 rw [hSieved_eq]
 have hG_m:=hG_lb z hz_ge_Z0
 dsimp only at hG_m
 set y:ℕ:=Nat.floor ((z:ℝ)^((1:ℝ)/60))
 have hlogy_lb:((m:ℝ)+1)/2000000≤log (y:ℝ):=log_floor_rpow_lb m hm_big
 have hG_ge:cG*(1/(2000000:ℝ))^6*((m:ℝ)+1)^6 ≤ ∑ l∈Divs,∏ r∈l.primeFactors,(g r/(1-g r)):=by
   have hpow6:(((m:ℝ)+1)/2000000)^6≤(log (y:ℝ))^6 :=pow_le_pow_left₀ (by positivity) hlogy_lb 6
   have heq:(((m:ℝ)+1)/2000000)^6=(1/(2000000:ℝ))^6*((m:ℝ)+1)^6:=by ring
   have h1:=mul_le_mul_of_nonneg_left (heq ▸ hpow6) hcG_pos.le
   have h2:cG*((1/(2000000:ℝ))^6*((m:ℝ)+1)^6) =cG*(1/(2000000:ℝ))^6*((m:ℝ)+1)^6:=by ring
   linarith only [hG_m,h1,h2]
 have hY_ub:Y≤704*(K:ℝ)^2*(X:ℝ)*log ((m:ℝ)+2):=by
   dsimp only [Y]
   have h1:8*cMoebius≤16:=by linarith only [hcM_le]
   have h2:8*cMoebius*(R:ℝ)^2≤64*(K:ℝ)^2*(X:ℝ):=by
     have ha:=mul_le_mul h1 hR_sq_ub (by positivity) (by norm_num)
     have heq:16*(4*(K:ℝ)^2*(X:ℝ))=64*(K:ℝ)^2*(X:ℝ):=by ring
     linarith only [ha,heq]
   have hlog_rc_nn:0≤log ((R:ℝ)/(C_small:ℝ)) :=log_nonneg ((one_le_div (by positivity:(0:ℝ)<(C_small:ℝ))).mpr (by exact_mod_cast hC_le_R))
   have hb:=mul_le_mul h2 hlog_RC hlog_rc_nn (by positivity)
   have heq:64*(K:ℝ)^2*(X:ℝ)*(11*log ((m:ℝ)+2)) =704*(K:ℝ)^2*(X:ℝ)*log ((m:ℝ)+2):=by ring
   linarith only [hb,heq]
 have hmain_bnd:Y/(∑ l∈Divs,∏ r∈l.primeFactors,(g r/(1-g r))) ≤ C_main*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
   have hdenom_pos:0< cG*(1/(2000000:ℝ))^6*((m:ℝ)+1)^6:=by positivity
   have hlog_m_nn:0≤log ((m:ℝ)+2) :=log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m])
   calc Y/(∑ l∈Divs,∏ r∈l.primeFactors,(g r/(1-g r)))
       ≤ (704*(K:ℝ)^2*(X:ℝ)*log ((m:ℝ)+2)) /(cG*(1/(2000000:ℝ))^6*((m:ℝ)+1)^6) :=div_le_div₀ (by positivity) hY_ub hdenom_pos hG_ge
     _=C_main*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by dsimp only [C_main];field_simp
 have herr_bnd:∑ d1∈Divs,∑ d2∈Divs,Err (Nat.lcm d1 d2) ≤ C_e*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6 :=single_form_err_sum_bound K hK C_err hCerr_pos m X R C_small z Pset hm_big hX_pos hX_ge1
     hz_ge1 hz_ub hR_ub hR_div_C (hM_err m hm_err)
 have hsum_final:(C_main+C_e)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6 =C_main*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6 +C_e*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by ring
 linarith only [hsieve,hmain_bnd,herr_bnd,hsum_final]
noncomputable def badModLocal (p:ℕ) (σ A B C:ℤ) (r:ℕ) (g:ZMod r × ZMod r × ZMod r × ZMod r):Prop :=
 let a:=g.1
 let b:=g.2.1
 let c:=g.2.2.1
 let d:=g.2.2.2
 let w1:=(A:ZMod r)*a^2+(B:ZMod r)*a*c+(C:ZMod r)*c^2
 let w2:=(A:ZMod r)*b^2+(B:ZMod r)*b*d+(C:ZMod r)*d^2
 let t:=2*(A:ZMod r)*a*b+(B:ZMod r)*(a*d+b*c)+2*(C:ZMod r)*c*d
 w1=0∨w2=0∨t+(p:ZMod r)=0 ∨((p:ZMod r)+1)*t-(p:ZMod r)^2+(p:ZMod r)=0 ∨((p:ZMod r)-1)*t-(p:ZMod r)^2-(p:ZMod r)=0 ∨t^2-(((p:ℤ)^2+4*σ:ℤ):ZMod r)=0
private lemma not_badMod_of_mem_S (p X q w1 w2 r:ℕ) (hp300:300<p) (σ A B C a b c d:ℤ) (hσ:σ=(p:ℤ)∨σ=-(p:ℤ)) (_hX:10*p^2≤X) (hr_prime:r.Prime) (hr_gt:10*p^2<r) (hr_lt:r<X) (hXq:X≤q) (hq_prime:q.Prime) (hp1_prime:(p*(q-p)+q).Prime) (hp2_prime:(p*(q-p)-q).Prime) (hquad_avoid:∀ r'∈range (X+1),r'.Prime→¬ r'∣q*(q-p)+p∧¬ r'∣q*(q-p)-p) (hw1_gt:X<w1) (hw12:w1<w2) (hw1_prime:w1.Prime) (hw2_prime:w2.Prime) (hw1_eq:(w1:ℤ)=A*a^2+B*a*c+C*c^2) (hw2_eq:(w2:ℤ)=A*b^2+B*b*d+C*d^2) (ht_eq:2*(q:ℤ)-(p:ℤ)=2*A*a*b+B*(a*d+b*c)+2*C*c*d) : ¬ badModLocal p σ A B C r ((a:ZMod r),(b:ZMod r),(c:ZMod r),(d:ZMod r)):=by
 have:Fact r.Prime:=⟨hr_prime⟩
 have h2_ndvd:¬ r∣2:=fun h=>by
   have:=Nat.le_of_dvd (by norm_num) h;nlinarith
 have h4_ndvd:¬ r∣4:=fun h=>by
   have:=Nat.le_of_dvd (by norm_num) h;nlinarith
 have hpq:p<q:=by nlinarith
 have h2pq:2*p≤q:=by nlinarith
 have hlow1:q≤p*(q-p):=by
   have h1:q≤2*(q-p):=by omega
   have h2:2*(q-p)≤p*(q-p):=Nat.mul_le_mul_right _ (by omega)
   omega
 have hlow2:p≤q*(q-p):=hpq.le.trans (Nat.le_mul_of_pos_right _ (by omega))
 have hw1_mod:((A:ZMod r)*(a:ZMod r)^2+(B:ZMod r)*(a:ZMod r)*(c:ZMod r) +(C:ZMod r)*(c:ZMod r)^2)=(w1:ZMod r):=by
   have:=congrArg (Int.cast (R:=ZMod r)) hw1_eq;simpa using this.symm
 have hw2_mod:((A:ZMod r)*(b:ZMod r)^2+(B:ZMod r)*(b:ZMod r)*(d:ZMod r) +(C:ZMod r)*(d:ZMod r)^2)=(w2:ZMod r):=by
   have:=congrArg (Int.cast (R:=ZMod r)) hw2_eq;simpa using this.symm
 have ht_mod:(2*(A:ZMod r)*(a:ZMod r)*(b:ZMod r) +(B:ZMod r)*((a:ZMod r)*(d:ZMod r)+(b:ZMod r)*(c:ZMod r)) +2*(C:ZMod r)*(c:ZMod r)*(d:ZMod r))=2*(q:ZMod r)-(p:ZMod r):=by
   have:=congrArg (Int.cast (R:=ZMod r)) ht_eq;simpa using this.symm
 have hnot_dvd_prime:∀ n:ℕ,n.Prime→ r<n→(n:ZMod r)≠0:=by
   intro n hn hlt h0;rw [ZMod.natCast_eq_zero_iff] at h0
   have:=(Nat.dvd_prime hn).mp h0 |>.resolve_left hr_prime.ne_one
   omega
 unfold badModLocal;dsimp only;rw [hw1_mod,hw2_mod,ht_mod]
 rintro (h1 | h2 | h3 | h4 | h5 | h6)
 · exact hnot_dvd_prime w1 hw1_prime (hr_lt.trans hw1_gt) h1
 · exact hnot_dvd_prime w2 hw2_prime (hr_lt.trans (hw1_gt.trans hw12)) h2
 · have h2q:((2*q:ℕ):ZMod r)=0:=by push_cast;linear_combination h3
   rw [ZMod.natCast_eq_zero_iff] at h2q
   rcases hr_prime.dvd_mul.mp h2q with h | h
   · exact h2_ndvd h
   · exact hnot_dvd_prime q hq_prime (lt_of_lt_of_le hr_lt hXq) (ZMod.natCast_eq_zero_iff q r |>.mpr h)
 · have heq:((2*(p*(q-p)+q):ℕ):ZMod r)=0:=by
     rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hpq.le,Nat.cast_ofNat];linear_combination h4
   rw [ZMod.natCast_eq_zero_iff] at heq
   rcases hr_prime.dvd_mul.mp heq with h | h
   · exact h2_ndvd h
   · have hgt:r<p*(q-p)+q:=by nlinarith
     exact hnot_dvd_prime _ hp1_prime hgt ((ZMod.natCast_eq_zero_iff _ r).mpr h)
 · have heq:((2*(p*(q-p)-q):ℕ):ZMod r)=0:=by
     rw [Nat.cast_mul,Nat.cast_sub hlow1,Nat.cast_mul,Nat.cast_sub hpq.le,Nat.cast_ofNat];linear_combination h5
   rw [ZMod.natCast_eq_zero_iff] at heq
   rcases hr_prime.dvd_mul.mp heq with h | h
   · exact h2_ndvd h
   · have hgt:r<p*(q-p)-q:=by
       have h1':2*q≤p*(q-p):=by
         have:2*(q-p)+2*p=2*q:=by omega
         have:3*(q-p)≤p*(q-p):=Nat.mul_le_mul_right _ (by omega)
         nlinarith
       omega
     exact hnot_dvd_prime _ hp2_prime hgt ((ZMod.natCast_eq_zero_iff _ r).mpr h)
 · have hav:=hquad_avoid r (mem_range.mpr (by omega)) hr_prime
   rcases hσ with rfl | rfl
   · have heq:((4*(q*(q-p)-p):ℕ):ZMod r)=0:=by
       rw [Nat.cast_mul,Nat.cast_sub hlow2,Nat.cast_mul,Nat.cast_sub hpq.le,Nat.cast_ofNat]
       have h6':(2*(q:ZMod r)-(p:ZMod r))^2-((p:ZMod r)^2+4*(p:ZMod r))=0:=by simpa using h6
       linear_combination h6'
     rw [ZMod.natCast_eq_zero_iff] at heq
     rcases hr_prime.dvd_mul.mp heq with h | h
     · exact h4_ndvd h
     · exact hav.2 h
   · have heq:((4*(q*(q-p)+p):ℕ):ZMod r)=0:=by
       rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hpq.le,Nat.cast_ofNat]
       have h6':(2*(q:ZMod r)-(p:ZMod r))^2-((p:ZMod r)^2-4*(p:ZMod r))=0:=by simpa [mul_neg,sub_eq_add_neg] using h6
       linear_combination h6'
     rw [ZMod.natCast_eq_zero_iff] at heq
     rcases hr_prime.dvd_mul.mp heq with h | h
     · exact h4_ndvd h
     · exact hav.1 h
open Classical in
private lemma E_card_le_forms_small_sieved (p:ℕ) (hp300:300<p) (σ:ℤ) (hσ:σ=(p:ℤ)∨σ=-(p:ℤ)) (K X C_small z:ℕ) (hX_ge_p:10*p^2≤X) (hz_lt_X:z<X) (hbox:∀ q w1 w2:ℕ,X≤q→q<2*X→X<w1→w1<w2→w2<4*X → (q:ℤ)^2-(p:ℤ)*q+σ=(w1:ℤ)*w2 → ∃ f∈((Icc (-((p:ℤ)^2-4*σ)) ((p:ℤ)^2-4*σ)) ×ˢ ((Icc (-((p:ℤ)^2-4*σ)) ((p:ℤ)^2-4*σ)) ×ˢ (Icc (-((p:ℤ)^2-4*σ)) ((p:ℤ)^2-4*σ)))).filter (fun f=>f.1≠0∧f.2.1^2-4*f.1*f.2.2=(p:ℤ)^2-4*σ),∃ a b c d:ℤ,a*d-b*c=1 ∧
         |a|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
         |b|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
         |c|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
         |d|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
         (w1:ℤ)=f.1*a^2+f.2.1*a*c+f.2.2*c^2 ∧
         (w2:ℤ)=f.1*b^2+f.2.1*b*d+f.2.2*d^2 ∧
         2*(q:ℤ)-(p:ℤ) =2*f.1*a*b+f.2.1*(a*d+b*c)+2*f.2.2*c*d) :
   let Δ:ℤ:=(p:ℤ)^2-4*σ
   let Forms:Finset (ℤ × ℤ × ℤ) :=((Icc (-Δ) Δ) ×ˢ ((Icc (-Δ) Δ) ×ˢ (Icc (-Δ) Δ))).filter
       (fun f=>f.1≠0∧f.2.1^2-4*f.1*f.2.2=Δ)
   let R:ℕ:=K*(Nat.sqrt X+1)
   let Pset:=(Ioc (10*p^2) z).filter Nat.Prime
   let S:=(Ico X (2*X)).filter fun q =>
     q.Prime∧(p*(q-p)+q).Prime∧(p*(q-p)-q).Prime ∧
     ∀ r∈range (X+1),r.Prime→¬ r∣q*(q-p)+p∧¬ r∣q*(q-p)-p
   let Eσ:=S.filter fun q:ℕ=>∃ w∈(Ioo X (4*X)) ×ˢ (Ioo X (4*X)),w.1.Prime∧w.2.Prime∧w.1<w.2∧(q:ℤ)^2-(p:ℤ)*q+σ=(w.1:ℤ)*w.2
   let SmallSet:Finset (ℤ × ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(C_small:ℤ)) C_small) ×ˢ (Icc (-(R:ℤ)) R)))).filter
       (fun g=>g.1*g.2.2.2-g.2.1*g.2.2.1=1)
   let U:Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
       (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
   let SievedOf:ℤ × ℤ × ℤ→Finset (ℤ × ℤ × ℤ):=fun f =>
     U.filter (fun acd=>∀ r∈Pset,¬ badModLocal p σ f.1 f.2.1 f.2.2 r ((acd.1:ZMod r),(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod r),(acd.2.1:ZMod r),(acd.2.2:ZMod r)))
   (Eσ.card:ℝ)≤(Forms.card:ℝ)*(SmallSet.card:ℝ) +∑ f∈Forms.attach,((SievedOf f.1).card:ℝ):=by
 classical
 intro Δ Forms R Pset S Eσ SmallSet U SievedOf
 let q_of_small:(ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)→ℤ:=fun fg =>
   2*fg.1.1*fg.2.1*fg.2.2.1+fg.1.2.1*(fg.2.1*fg.2.2.2.2+fg.2.2.1*fg.2.2.2.1) +
   2*fg.1.2.2*fg.2.2.2.1*fg.2.2.2.2
 let q_of_large:(ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)→ℤ:=fun facd =>
   let b:=(facd.2.1*facd.2.2.2-1)/facd.2.2.1
   2*facd.1.1*facd.2.1*b+facd.1.2.1*(facd.2.1*facd.2.2.2+b*facd.2.2.1) +
   2*facd.1.2.2*facd.2.2.1*facd.2.2.2
 let ImSmall:=(Forms ×ˢ SmallSet).image q_of_small
 let ImLarge:=Forms.biUnion (fun f=>(SievedOf f).image (fun acd=>q_of_large (f,acd)))
 have hE_sub:Eσ.image (fun q:ℕ=>2*(q:ℤ)-(p:ℤ))⊆ImSmall∪ImLarge:=by
   intro t ht
   obtain ⟨q,hqE,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨hqS,w,hw_mem,hw1_pr,hw2_pr,hw12,hqrel⟩:=mem_filter.mp hqE
   obtain ⟨hq_ico,hq_pr,hp1_pr,hp2_pr,hquad_av⟩:=mem_filter.mp hqS
   have ⟨hXq,hq2X⟩:=mem_Ico.mp hq_ico
   have ⟨hw1_ioo,hw2_ioo⟩:=mem_product.mp hw_mem
   have hXw1:=(mem_Ioo.mp hw1_ioo).1
   have hw24:=(mem_Ioo.mp hw2_ioo).2
   obtain ⟨f,hf,a,b,c,d,hdet,ha,hb,hc,hd,hw1_eq,hw2_eq,ht_eq⟩ :=hbox q w.1 w.2 hXq hq2X hXw1 hw12 hw24 hqrel
   rw [Finset.mem_union]
   by_cases hc_small:|c|≤(C_small:ℤ)
   · left
     refine Finset.mem_image.mpr ⟨(f,(a,b,c,d)),mem_product.mpr ⟨hf,?_⟩,?_⟩
     · simp only [SmallSet,mem_filter,mem_product,mem_Icc]
       have ha':=abs_le.mp ha
       have hb':=abs_le.mp hb
       have hc':=abs_le.mp hc_small
       have hd':=abs_le.mp hd
       have hRcast:(R:ℤ)=(K:ℤ)*((Nat.sqrt X:ℤ)+1):=by dsimp only [R];push_cast;ring
       rw [hRcast];exact ⟨⟨ha',hb',hc',hd'⟩,hdet⟩
     · dsimp only [q_of_small];exact ht_eq.symm
   · right
     push Not at hc_small
     have hc_ne:c≠0:=by intro h0;rw [h0,abs_zero] at hc_small;omega
     have hcdvd:c∣(a*d-1):=⟨b,by linarith⟩
     have hb_eq:(a*d-1)/c=b:=by
       have h1:a*d-1=c*b:=by linarith
       rw [h1,Int.mul_ediv_cancel_left _ hc_ne]
     refine mem_biUnion.mpr ⟨f,hf,Finset.mem_image.mpr ⟨(a,c,d),?_,?_⟩⟩
     · simp only [SievedOf,U,mem_filter,mem_product,mem_Icc]
       have ha':=abs_le.mp ha
       have hc':=abs_le.mp hc
       have hd':=abs_le.mp hd
       have hRcast:(R:ℤ)=(K:ℤ)*((Nat.sqrt X:ℤ)+1):=by dsimp only [R];push_cast;ring
       refine ⟨⟨⟨⟨by omega,by omega⟩,⟨⟨by omega,by omega⟩,hc_small⟩,⟨by omega,by omega⟩⟩,hcdvd⟩,?_⟩
       intro r hr
       have hr_pr:=(mem_filter.mp hr).2
       have ⟨hr_gt,hr_le⟩:=mem_Ioc.mp (mem_filter.mp hr).1
       rw [hb_eq]
       exact not_badMod_of_mem_S p X q w.1 w.2 r hp300 σ f.1 f.2.1 f.2.2 a b c d hσ hX_ge_p
         hr_pr hr_gt (lt_of_le_of_lt hr_le hz_lt_X) hXq hq_pr hp1_pr hp2_pr hquad_av
         hXw1 hw12 hw1_pr hw2_pr hw1_eq hw2_eq ht_eq
     · dsimp only [q_of_large];rw [hb_eq];exact ht_eq.symm
 have hinj:Set.InjOn (fun q:ℕ=>2*(q:ℤ)-(p:ℤ)) (Eσ:Set ℕ):=by
   intro q1 _ q2 _ h;dsimp only at h;omega
 have h1:Eσ.card≤(ImSmall∪ImLarge).card:=by
   rw [← card_image_of_injOn hinj];exact card_le_card hE_sub
 have h2:(ImSmall∪ImLarge).card≤ImSmall.card+ImLarge.card:=card_union_le _ _
 have h3:ImSmall.card≤Forms.card*SmallSet.card :=(card_image_le).trans (by rw [card_product])
 have h4:ImLarge.card≤∑ f∈Forms.attach,(SievedOf f.1).card:=by
   calc ImLarge.card≤∑ f∈Forms,((SievedOf f).image (fun acd=>q_of_large (f,acd))).card :=
         card_biUnion_le
     _≤∑ f∈Forms,(SievedOf f).card:=sum_le_sum fun f _=>card_image_le
     _=∑ f∈Forms.attach,(SievedOf f.1).card:=(sum_attach Forms (fun f=>(SievedOf f).card)).symm
 have htot:Eσ.card≤Forms.card*SmallSet.card+∑ f∈Forms.attach,(SievedOf f.1).card:=by omega
 exact_mod_cast htot
private lemma small_set_asymptotic_bound (K m:ℕ) (hK:0<K) (hm_100:100≤ m) (hm6:((m:ℝ)+1)^6≤((2^m:ℕ):ℝ)^((1:ℝ)/2)) (h_small_c:∀ R C_small:ℕ,1≤R → ((((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(C_small:ℤ)) C_small) ×ˢ (Icc (-(R:ℤ)) R)))).filter (fun g=>g.1*g.2.2.2-g.2.1*g.2.2.1=1)).card:ℝ) ≤ 12*(R:ℝ)+8*(C_small:ℝ)*(R:ℝ)*(log (R:ℝ)+2)) :
   let X:ℕ:=2^m
   let R:ℕ:=K*(Nat.sqrt X+1)
   let C_small:ℕ:=R/(m+1)^10
   let SmallSet:Finset (ℤ × ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(C_small:ℤ)) C_small) ×ˢ (Icc (-(R:ℤ)) R)))).filter
       (fun g=>g.1*g.2.2.2-g.2.1*g.2.2.1=1)
   (SmallSet.card:ℝ) ≤ (24*(K:ℝ)+32*(K:ℝ)^2*(log (2*(K:ℝ))+3)) *(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
 intro X R C_small SmallSet
 have hX_pos:(0:ℝ)<(X:ℝ):=by positivity
 have hX_ge1:(1:ℝ)≤(X:ℝ):=by exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
 have hR_ge1:1≤R:=Nat.mul_pos hK (Nat.succ_pos _)
 have hR_ub:(R:ℝ)≤2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2):=by
   have hsq:((Nat.sqrt X:ℝ))^2≤(X:ℝ):=by
     exact_mod_cast (by simpa [sq] using Nat.sqrt_le X:(Nat.sqrt X)^2≤X)
   have h1:(Nat.sqrt X:ℝ)≤(X:ℝ)^((1:ℝ)/2):=by
     calc (Nat.sqrt X:ℝ)=(((Nat.sqrt X:ℝ))^2)^((1:ℝ)/2):=by
           rw [← rpow_natCast,← rpow_mul (by positivity)];norm_num
       _≤(X:ℝ)^((1:ℝ)/2):=rpow_le_rpow (by positivity) hsq (by norm_num)
   have h2:(1:ℝ)≤(X:ℝ)^((1:ℝ)/2):=one_le_rpow hX_ge1 (by norm_num)
   have hReq:(R:ℝ)=(K:ℝ)*((Nat.sqrt X:ℝ)+1):=by dsimp only [R];push_cast;ring
   have h3:(Nat.sqrt X:ℝ)+1≤2*(X:ℝ)^((1:ℝ)/2):=by linarith only [h1,h2]
   have h4:=mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg K)
   linarith only [hReq,h4]
 have hR_sq_ub:(R:ℝ)^2≤4*(K:ℝ)^2*(X:ℝ):=by
   have h1:(R:ℝ)^2≤(2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2))^2 :=pow_le_pow_left₀ (Nat.cast_nonneg R) hR_ub 2
   have h2:((X:ℝ)^((1:ℝ)/2))^2=(X:ℝ):=by rw [sq,← rpow_add hX_pos];norm_num
   have h3:(2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2))^2=4*(K:ℝ)^2*((X:ℝ)^((1:ℝ)/2))^2:=by ring
   rw [h3,h2] at h1;exact h1
 have hsc:=h_small_c R C_small hR_ge1
 have hlog_ge1:(1:ℝ)≤log ((m:ℝ)+2):=by
   have he:Real.exp 1≤(m:ℝ)+2:=by
     have h1:Real.exp 1<3:=Real.exp_one_lt_d9.trans (by norm_num)
     have h2:(3:ℝ)≤(m:ℝ)+2:=by exact_mod_cast (by omega:3≤ m+2)
     linarith only [h1,h2]
   calc (1:ℝ)=log (Real.exp 1):=(log_exp 1).symm
     _≤log ((m:ℝ)+2):=log_le_log (exp_pos 1) he
 have h12R:12*(R:ℝ)≤24*(K:ℝ)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
   rw [le_div_iff₀ (by positivity:(0:ℝ)<((m:ℝ)+1)^6)]
   have hXsq:(X:ℝ)^((1:ℝ)/2)*(X:ℝ)^((1:ℝ)/2)=(X:ℝ):=by rw [← rpow_add hX_pos];norm_num
   calc 12*(R:ℝ)*((m:ℝ)+1)^6
       ≤ 12*(2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2))*(X:ℝ)^((1:ℝ)/2):=by
         have ha:12*(R:ℝ)≤12*(2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2)):=by linarith only [hR_ub]
         exact mul_le_mul ha hm6 (by positivity) (by positivity)
     _=24*(K:ℝ)*((X:ℝ)^((1:ℝ)/2)*(X:ℝ)^((1:ℝ)/2)):=by ring
     _=24*(K:ℝ)*(X:ℝ):=by rw [hXsq]
     _≤24*(K:ℝ)*(X:ℝ)*log ((m:ℝ)+2):=le_mul_of_one_le_right (by positivity) hlog_ge1
 have hC_le:(C_small:ℝ)≤(R:ℝ)/((m:ℝ)+1)^10:=by
   rw [le_div_iff₀ (by positivity:(0:ℝ)<((m:ℝ)+1)^10)]
   have h1:C_small*(m+1)^10≤R:=Nat.div_mul_le_self R ((m+1)^10)
   have h1R:(C_small:ℝ)*(((m+1)^10:ℕ):ℝ)≤(R:ℝ):=by exact_mod_cast h1
   have hcast:(((m+1)^10:ℕ):ℝ)=((m:ℝ)+1)^10:=by push_cast;ring
   rwa [hcast] at h1R
 have hlogK_nn:0≤log (2*(K:ℝ)):=log_nonneg (by
   have hK1:(1:ℝ)≤(K:ℝ):=by exact_mod_cast hK
   linarith only [hK1])
 have hlogR_ub:log (R:ℝ)+2≤(log (2*(K:ℝ))+3)*((m:ℝ)+1):=by
   have h1:log (R:ℝ)≤log (2*(K:ℝ))+((m:ℝ)/2)*log 2:=by
     calc log (R:ℝ)≤log (2*(K:ℝ)*(X:ℝ)^((1:ℝ)/2)) :=
           log_le_log (by positivity) hR_ub
       _=log (2*(K:ℝ))+log ((X:ℝ)^((1:ℝ)/2)) :=log_mul (by positivity) (by positivity)
       _=log (2*(K:ℝ))+((1:ℝ)/2)*log (X:ℝ):=by rw [log_rpow hX_pos]
       _=log (2*(K:ℝ))+((m:ℝ)/2)*log 2:=by dsimp only [X];rw [Nat.cast_pow,Nat.cast_ofNat,log_pow];ring
   have hlog2_le:log 2≤1:=by linarith [Real.log_two_lt_d9]
   have hm_nn:(0:ℝ)≤(m:ℝ):=Nat.cast_nonneg m
   nlinarith only [h1,hlog2_le,hlogK_nn,hm_nn]
 have h8CR:8*(C_small:ℝ)*(R:ℝ)*(log (R:ℝ)+2) ≤ 32*(K:ℝ)^2*(log (2*(K:ℝ))+3)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
   have hlogR_nn:0≤log (R:ℝ)+2:=by
     have h1:(1:ℝ)≤(R:ℝ):=by exact_mod_cast hR_ge1
     linarith [log_nonneg h1]
   have hstep:8*(C_small:ℝ)*(R:ℝ)*(log (R:ℝ)+2) ≤ 8*((R:ℝ)^2/((m:ℝ)+1)^10)*((log (2*(K:ℝ))+3)*((m:ℝ)+1)):=by
     have ha:8*(C_small:ℝ)*(R:ℝ)≤8*((R:ℝ)^2/((m:ℝ)+1)^10):=by
       have hm:=mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg R)
       have heq:(R:ℝ)/((m:ℝ)+1)^10*(R:ℝ)=(R:ℝ)^2/((m:ℝ)+1)^10:=by ring
       linarith only [hm,heq]
     exact mul_le_mul ha hlogR_ub hlogR_nn (by positivity)
   have hstep2:8*((R:ℝ)^2/((m:ℝ)+1)^10)*((log (2*(K:ℝ))+3)*((m:ℝ)+1)) ≤ 32*(K:ℝ)^2*(log (2*(K:ℝ))+3)*(X:ℝ)/((m:ℝ)+1)^9:=by
     have hrew:8*((R:ℝ)^2/((m:ℝ)+1)^10)*((log (2*(K:ℝ))+3)*((m:ℝ)+1)) =8*(log (2*(K:ℝ))+3)*(R:ℝ)^2/((m:ℝ)+1)^9:=by
       have hne:((m:ℝ)+1)≠0:=by positivity
       field_simp
     rw [hrew]
     apply div_le_div_of_nonneg_right _ (by positivity)
     have hm:=mul_le_mul_of_nonneg_left hR_sq_ub (by positivity:0≤8*(log (2*(K:ℝ))+3))
     have heq:8*(log (2*(K:ℝ))+3)*(4*(K:ℝ)^2*(X:ℝ)) =32*(K:ℝ)^2*(log (2*(K:ℝ))+3)*(X:ℝ):=by ring
     linarith only [hm,heq]
   have hstep3:32*(K:ℝ)^2*(log (2*(K:ℝ))+3)*(X:ℝ)/((m:ℝ)+1)^9 ≤ 32*(K:ℝ)^2*(log (2*(K:ℝ))+3)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
     have hpow_le:((m:ℝ)+1)^6≤((m:ℝ)+1)^9 :=pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (by norm_num)
     calc _≤32*(K:ℝ)^2*(log (2*(K:ℝ))+3)*(X:ℝ)/((m:ℝ)+1)^6 :=
           div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
       _≤_:=div_le_div_of_nonneg_right
           (le_mul_of_one_le_right (by positivity) hlog_ge1) (by positivity)
   linarith only [hstep,hstep2,hstep3]
 have hsum_c:(24*(K:ℝ)+32*(K:ℝ)^2*(log (2*(K:ℝ))+3)) *(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6 =24*(K:ℝ)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6 +32*(K:ℝ)^2*(log (2*(K:ℝ))+3)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by ring
 linarith only [hsc,h12R,h8CR,hsum_c]
lemma half_E_card_bound (p:ℕ) (hp:p.Prime) (hp300:300<p) (σ:ℤ) (hσ:σ=(p:ℤ)∨σ=-(p:ℤ)) (cMoebius C_err:ℝ) (hcM_pos:0< cMoebius) (hcM_le:cMoebius≤2) (hCerr_pos:0<C_err) (h_box:∃ K:ℕ,0<K∧∀ X:ℕ,10*p^2≤X→∀ q w1 w2:ℕ,X≤q→q<2*X→X<w1→w1<w2→w2<4*X → (q:ℤ)^2-(p:ℤ)*q+σ=(w1:ℤ)*w2 → ∃ f∈((Icc (-((p:ℤ)^2-4*σ)) ((p:ℤ)^2-4*σ)) ×ˢ ((Icc (-((p:ℤ)^2-4*σ)) ((p:ℤ)^2-4*σ)) ×ˢ (Icc (-((p:ℤ)^2-4*σ)) ((p:ℤ)^2-4*σ)))).filter (fun f=>f.1≠0∧f.2.1^2-4*f.1*f.2.2=(p:ℤ)^2-4*σ),∃ a b c d:ℤ,a*d-b*c=1 ∧
         |a|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
         |b|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
         |c|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
         |d|≤(K:ℤ)*((Nat.sqrt X:ℤ)+1) ∧
         (w1:ℤ)=f.1*a^2+f.2.1*a*c+f.2.2*c^2 ∧
         (w2:ℤ)=f.1*b^2+f.2.1*b*d+f.2.2*d^2 ∧
         2*(q:ℤ)-(p:ℤ) =2*f.1*a*b+f.2.1*(a*d+b*c)+2*f.2.2*c*d)
   (hsl2_card:∀ (r:ℕ) [Fact r.Prime],(SL2Mod r).card=r*(r^2-1))
   (h_loc:∀ (A B C:ℤ),A≠0→B^2-4*A*C=(p:ℤ)^2-4*σ → ∀ (r:ℕ) [Fact r.Prime],10*p^2<r→¬ ((r:ℤ)∣A) →
       let g:=(badCount (badModLocal p σ A B C) r:ℝ)/((SL2Mod r).card:ℝ)
       |g-(6+2*(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ) +(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ))/(r:ℝ)|≤25/(r:ℝ)^2 ∧
       2/(r:ℝ)≤g∧g≤10/(r:ℝ))
   (h_small_c:∀ R C_small:ℕ,1≤R → ((((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(C_small:ℤ)) C_small) ×ˢ (Icc (-(R:ℤ)) R)))).filter (fun g=>g.1*g.2.2.2-g.2.1*g.2.2.1=1)).card:ℝ) ≤ 12*(R:ℝ)+8*(C_small:ℝ)*(R:ℝ)*(log (R:ℝ)+2))
   (h_sl2_count:∀ (R C_small D:ℕ),1≤C_small→C_small≤R→Squarefree D→D≤R → ∀ g0:ZMod D × ZMod D × ZMod D × ZMod D,g0.1*g0.2.2.2-g0.2.1*g0.2.2.1=1 →
       let U:Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
           (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
       let Cong:=U.filter (fun acd =>(acd.1:ZMod D)=g0.1 ∧(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod D)=g0.2.1 ∧(acd.2.1:ZMod D)=g0.2.2.1 ∧(acd.2.2:ZMod D)=g0.2.2.2)
       |(Cong.card:ℝ) - (8*cMoebius*(R:ℝ)^2*log ((R:ℝ)/(C_small:ℝ))) /(∏ r∈D.primeFactors,((r:ℝ)*((r:ℝ)^2-1)))| ≤
       C_err*(R:ℝ)^((31:ℝ)/16)*(D:ℝ)^((1:ℝ)/8)*((R:ℝ)/(C_small:ℝ)))
   (h_mert_inv:∃ C:ℝ,∀ y:ℕ,3≤y → log (log (y:ℝ))-C≤∑ r∈(Icc 1 y).filter Nat.Prime,(1:ℝ)/(r:ℝ))
   (h_jac:∀ (D:ℤ),0<D→D % 4=1→p≠2→(p:ℤ)∣D→¬ ((p:ℤ)^2∣D) → ∃ C:ℝ,∀ y:ℕ,2≤y →
       |∑ r∈(Icc 1 y).filter Nat.Prime,(jacobiSym D r:ℝ)/(r:ℝ)|≤C)
   (h_rankin:∀ (r0:ℕ) (h:ℕ→ℝ),(∀ r,r.Prime→ r0<r→0≤h r) → (∀ r,r.Prime→ r0<r→h r≤10/(r:ℝ)) → ∃ Z0:ℕ,∀ z:ℕ,Z0≤z →
       let y:=Nat.floor ((z:ℝ)^((1:ℝ)/60))
       let Pset:=(Ioc r0 z).filter Nat.Prime
       let Py:=(Ioc r0 y).filter Nat.Prime
       (1/2:ℝ)*∏ r∈Py,(1+h r) ≤ ∑ l∈(Icc 1 z).filter (fun l=>Squarefree l∧∀ r∈l.primeFactors,r∈Pset),∏ r∈l.primeFactors,h r) :
   ∃ (Nσ:ℕ) (Cσ:ℝ),0<Cσ∧∀ m:ℕ,Nσ≤ m →
     let X:=2^m
     let S:=(Ico X (2*X)).filter fun q =>
       q.Prime∧(p*(q-p)+q).Prime∧(p*(q-p)-q).Prime ∧
       ∀ r∈range (X+1),r.Prime→¬ r∣q*(q-p)+p∧¬ r∣q*(q-p)-p
     let Eσ:=S.filter fun q:ℕ=>∃ w∈(Ioo X (4*X)) ×ˢ (Ioo X (4*X)),w.1.Prime∧w.2.Prime∧w.1<w.2∧(q:ℤ)^2-(p:ℤ)*q+σ=(w.1:ℤ)*w.2
     (Eσ.card:ℝ)≤Cσ*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
 classical
 obtain ⟨K,hK,hbox⟩:=h_box
 let Δ:ℤ:=(p:ℤ)^2-4*σ
 let Forms:Finset (ℤ × ℤ × ℤ) :=((Icc (-Δ) Δ) ×ˢ ((Icc (-Δ) Δ) ×ˢ (Icc (-Δ) Δ))).filter
     (fun f=>f.1≠0∧f.2.1^2-4*f.1*f.2.2=Δ)
 have hper_form:∀ f∈Forms,∃ (Nf:ℕ) (Cf:ℝ),0<Cf∧∀ m:ℕ,Nf≤ m →
     let X:ℕ:=2^m
     let R:ℕ:=K*(Nat.sqrt X+1)
     let C_small:ℕ:=R/(m+1)^10
     let z:ℕ:=Nat.floor ((X:ℝ)^((1:ℝ)/2000))
     let Pset:=(Ioc (10*p^2) z).filter Nat.Prime
     let U:Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
         (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
     let Sieved:=U.filter (fun acd=>∀ r∈Pset,¬ badModLocal p σ f.1 f.2.1 f.2.2 r ((acd.1:ZMod r),(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod r),(acd.2.1:ZMod r),(acd.2.2:ZMod r)))
     (Sieved.card:ℝ)≤Cf*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
   intro f hf
   have hf_mem:=mem_filter.mp hf
   have hf_bnd:=mem_Icc.mp (mem_product.mp hf_mem.1).1
   have hA_ne:f.1≠0:=hf_mem.2.1
   have hdisc:f.2.1^2-4*f.1*f.2.2=Δ:=hf_mem.2.2
   have hloc_f:∀ (r:ℕ) [Fact r.Prime],10*p^2<r →
       let g:=(badCount (badModLocal p σ f.1 f.2.1 f.2.2) r:ℝ)/((SL2Mod r).card:ℝ)
       |g-(6+2*(jacobiSym ((p:ℤ)^2-4*σ) r:ℝ) +(jacobiSym ((p:ℤ)^2+4*σ) r:ℝ))/(r:ℝ)|≤25/(r:ℝ)^2 ∧
       2/(r:ℝ)≤g∧g≤10/(r:ℝ):=by
     intro r _ hr
     have hrA:¬ ((r:ℤ)∣f.1):=by
       intro hdiv
       have hle:r≤f.1.natAbs:=Nat.le_of_dvd (Int.natAbs_pos.mpr hA_ne) (Int.natCast_dvd.mp hdiv)
       have hΔ_lt:Δ<10*(p:ℤ)^2:=by
         have hpZ:(300:ℤ)<(p:ℤ):=by exact_mod_cast hp300
         dsimp only [Δ];rcases hσ with rfl | rfl <;> nlinarith
       have habs_le:(f.1.natAbs:ℤ)≤Δ:=by omega
       have hrZ:10*(p:ℤ)^2<(r:ℤ):=by exact_mod_cast hr
       omega
     exact h_loc f.1 f.2.1 f.2.2 hA_ne hdisc r hr hrA
   exact single_form_sieve_bound p hp hp300 σ hσ K hK cMoebius C_err hcM_pos hcM_le hCerr_pos
     (badModLocal p σ f.1 f.2.1 f.2.2) hsl2_card hloc_f h_sl2_count h_mert_inv h_jac h_rankin
 choose Nf_fn Cf_fn hCf_pos hCf_bnd using hper_form
 let N_forms:ℕ:=Forms.sup (fun f=>if h:f∈Forms then Nf_fn f h else 0)
 let C_forms:ℝ:=∑ f∈Forms.attach,Cf_fn f.1 f.2
 obtain ⟨M_small,hM_small⟩:=pow_le_two_pow_div 6 ((1:ℝ)/2) (by norm_num)
 let N_base:ℕ:=max (max (max N_forms M_small) (10*p^2+10)) 100
 let C_small_const:ℝ:=24*(K:ℝ)+32*(K:ℝ)^2*(log (2*(K:ℝ))+3)
 refine ⟨N_base,C_forms+(Forms.card:ℝ)*C_small_const+1,by
   have h1:0≤C_forms:=sum_nonneg fun f _=>(hCf_pos f.1 f.2).le
   have h2:0≤C_small_const:=by
     have:(1:ℝ)≤2*(K:ℝ):=by
       have:(1:ℝ)≤(K:ℝ):=by exact_mod_cast hK
       linarith
     have:0≤log (2*(K:ℝ)):=log_nonneg this
     positivity
   positivity,?_⟩
 intro m hm;dsimp only
 set X:ℕ:=2^m
 set R:ℕ:=K*(Nat.sqrt X+1)
 set C_small:ℕ:=R/(m+1)^10
 set z:ℕ:=Nat.floor ((X:ℝ)^((1:ℝ)/2000))
 set Pset:=(Ioc (10*p^2) z).filter Nat.Prime
 set S:=(Ico X (2*X)).filter fun q =>
   q.Prime∧(p*(q-p)+q).Prime∧(p*(q-p)-q).Prime ∧
   ∀ r∈range (X+1),r.Prime→¬ r∣q*(q-p)+p∧¬ r∣q*(q-p)-p
 set Eσ:=S.filter fun q:ℕ=>∃ w∈(Ioo X (4*X)) ×ˢ (Ioo X (4*X)),w.1.Prime∧w.2.Prime∧w.1<w.2∧(q:ℤ)^2-(p:ℤ)*q+σ=(w.1:ℤ)*w.2
 set SmallSet:Finset (ℤ × ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(R:ℤ)) R) ×ˢ ((Icc (-(C_small:ℤ)) C_small) ×ˢ (Icc (-(R:ℤ)) R)))).filter
     (fun g=>g.1*g.2.2.2-g.2.1*g.2.2.1=1)
 set U:Finset (ℤ × ℤ × ℤ) :=((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (((Icc (-(R:ℤ)) (R:ℤ)).filter (fun c:ℤ=>(C_small:ℤ) < |c|)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ)))).filter
     (fun acd=>acd.2.1∣(acd.1*acd.2.2-1))
 let SievedOf:ℤ × ℤ × ℤ→Finset (ℤ × ℤ × ℤ):=fun f =>
   U.filter (fun acd=>∀ r∈Pset,¬ badModLocal p σ f.1 f.2.1 f.2.2 r ((acd.1:ZMod r),(((acd.1*acd.2.2-1)/acd.2.1:ℤ):ZMod r),(acd.2.1:ZMod r),(acd.2.2:ZMod r)))
 have hm_forms:N_forms≤ m:=((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hm)
 have hm_small:M_small≤ m:=((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hm)
 have hm_p:10*p^2+10≤ m:=(le_max_right _ _).trans ((le_max_left _ _).trans hm)
 have hm_100:100≤ m:=(le_max_right _ _).trans hm
 have hX_ge_p:10*p^2≤X:=by
   have:m<2^m:=Nat.lt_two_pow_self
   dsimp only [X];omega
 have hz_lt_X:z<X:=by
   have hX_gt1:(1:ℝ)<(X:ℝ):=by
     have:2≤X:=by dsimp only [X];exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega:1≤ m))
     exact_mod_cast (by omega:1<X)
   have h1:(z:ℝ)≤(X:ℝ)^((1:ℝ)/2000):=Nat.floor_le (by positivity)
   have h2:(X:ℝ)^((1:ℝ)/2000)<(X:ℝ)^(1:ℝ) :=Real.rpow_lt_rpow_of_exponent_lt hX_gt1 (by norm_num)
   rw [rpow_one] at h2
   exact_mod_cast (lt_of_le_of_lt h1 h2)
 have hE_card_le:(Eσ.card:ℝ)≤(Forms.card:ℝ)*(SmallSet.card:ℝ) +∑ f∈Forms.attach,((SievedOf f.1).card:ℝ) :=E_card_le_forms_small_sieved p hp300 σ hσ K X C_small z hX_ge_p hz_lt_X (hbox X hX_ge_p)
 have hSmall_bnd:(SmallSet.card:ℝ) ≤ C_small_const*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6 :=small_set_asymptotic_bound K m hK hm_100 (hM_small m hm_small) h_small_c
 have hSieved_sum:∑ f∈Forms.attach,((SievedOf f.1).card:ℝ) ≤ C_forms*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
   calc ∑ f∈Forms.attach,((SievedOf f.1).card:ℝ)
       ≤ ∑ f∈Forms.attach,(Cf_fn f.1 f.2*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6):=by
         refine sum_le_sum fun f _=>?_
         have hNf_le:Nf_fn f.1 f.2≤ m:=by
           have h1:(if h:f.1∈Forms then Nf_fn f.1 h else 0)≤N_forms :=Finset.le_sup (f:=fun f=>if h:f∈Forms then Nf_fn f h else 0) f.2
           simp only [f.2,↓reduceDIte] at h1;exact h1.trans hm_forms
         exact hCf_bnd f.1 f.2 m hNf_le
     _=C_forms*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
         dsimp only [C_forms];rw [← sum_div,← sum_mul,← sum_mul]
 have hSmall_mul:=mul_le_mul_of_nonneg_left hSmall_bnd (Nat.cast_nonneg Forms.card)
 have hpos_extra:0≤(1:ℝ)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
   have:0≤log ((m:ℝ)+2):=log_nonneg (by linarith)
   positivity
 have hcomb_eq:(C_forms+(Forms.card:ℝ)*C_small_const+1)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6 =(Forms.card:ℝ)*(C_small_const*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6) +C_forms*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6 +(1:ℝ)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by ring
 linarith
theorem H2_from_half_bounds (h_half:∀ (p:ℕ),p.Prime→300<p→∀ (σ:ℤ),(σ=(p:ℤ)∨σ=-(p:ℤ)) → ∃ (Nσ:ℕ) (Cσ:ℝ),0<Cσ∧∀ m:ℕ,Nσ≤ m →
       let X:=2^m
       let S:=(Ico X (2*X)).filter fun q =>
         q.Prime∧(p*(q-p)+q).Prime∧(p*(q-p)-q).Prime ∧
         ∀ r∈range (X+1),r.Prime→¬ r∣q*(q-p)+p∧¬ r∣q*(q-p)-p
       let Eσ:=S.filter fun q:ℕ=>∃ w∈(Ioo X (4*X)) ×ˢ (Ioo X (4*X)),w.1.Prime∧w.2.Prime∧w.1<w.2∧(q:ℤ)^2-(p:ℤ)*q+σ=(w.1:ℤ)*w.2
       (Eσ.card:ℝ)≤Cσ*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6) :
   ∀ p:ℕ,p.Prime→300<p→∀ C:ℕ,∃ N:ℕ,∀ m≥N,
     let X:=2^m
     let S:=(Ico X (2*X)).filter fun q =>
       q.Prime∧(p*(q-p)+q).Prime∧(p*(q-p)-q).Prime ∧
       ∀ r∈range (X+1),r.Prime→¬ r∣q*(q-p)+p∧¬ r∣q*(q-p)-p
     let E:=S.filter fun q=>∃ w∈(Ioo X (4*X)) ×ˢ (Ioo X (4*X)),w.1.Prime∧w.2.Prime∧w.1<w.2∧(q*(q-p)+p=w.1*w.2∨q*(q-p)-p=w.1*w.2)
     C*(m+1)^5*E.card<X:=by
 intro p hp hp300 C
 obtain ⟨Np,Cp,hCp_pos,hEp⟩:=h_half p hp hp300 (p:ℤ) (Or.inl rfl)
 obtain ⟨Nm,Cm,hCm_pos,hEm⟩:=h_half p hp hp300 (-(p:ℤ)) (Or.inr rfl)
 let B:ℝ:=4*((C:ℝ)*(Cp+Cm)+1)
 let N:ℕ:=max (max (max Np Nm) (10*p^2+10)) (Nat.ceil (B^2)+4)
 refine ⟨N,fun m hm=>?_⟩
 dsimp only
 set X:=2^m
 set S:=(Ico X (2*X)).filter fun q =>
   q.Prime∧(p*(q-p)+q).Prime∧(p*(q-p)-q).Prime ∧
   ∀ r∈range (X+1),r.Prime→¬ r∣q*(q-p)+p∧¬ r∣q*(q-p)-p
 set E:=S.filter fun q=>∃ w∈(Ioo X (4*X)) ×ˢ (Ioo X (4*X)),w.1.Prime∧w.2.Prime∧w.1<w.2∧(q*(q-p)+p=w.1*w.2∨q*(q-p)-p=w.1*w.2)
 set Epos:=S.filter fun q:ℕ=>∃ w∈(Ioo X (4*X)) ×ˢ (Ioo X (4*X)),w.1.Prime∧w.2.Prime∧w.1<w.2∧(q:ℤ)^2-(p:ℤ)*q+(p:ℤ)=(w.1:ℤ)*w.2
 set Eneg:=S.filter fun q:ℕ=>∃ w∈(Ioo X (4*X)) ×ˢ (Ioo X (4*X)),w.1.Prime∧w.2.Prime∧w.1<w.2∧(q:ℤ)^2-(p:ℤ)*q+(-(p:ℤ))=(w.1:ℤ)*w.2
 have hm_Np:Np≤ m:=((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hm)
 have hm_Nm:Nm≤ m:=((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hm)
 have hm_p:10*p^2+10≤ m:=(le_max_right _ _).trans ((le_max_left _ _).trans hm)
 have hm_B:Nat.ceil (B^2)+4≤ m:=(le_max_right _ _).trans hm
 have hX_ge_p:10*p^2≤X:=by
   have:m<2^m:=Nat.lt_two_pow_self
   dsimp only [X];omega
 have hE_sub:E⊆Epos∪Eneg:=by
   intro q hq
   obtain ⟨hqS,w,hw_mem,hw1_pr,hw2_pr,hw12,hdisj⟩:=mem_filter.mp hq
   have hXq:X≤q:=(mem_Ico.mp (mem_filter.mp hqS).1).1
   have hpq_lt:p<q:=by nlinarith
   have hpq:p≤q:=hpq_lt.le
   have hlow:p≤q*(q-p):=by
     have:1≤q-p:=by omega
     nlinarith
   rw [Finset.mem_union]
   rcases hdisj with h1 | h2
   · left
     refine mem_filter.mpr ⟨hqS,w,hw_mem,hw1_pr,hw2_pr,hw12,?_⟩
     have h1Z:((q*(q-p)+p:ℕ):ℤ)=((w.1*w.2:ℕ):ℤ):=by exact_mod_cast h1
     rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hpq,Nat.cast_mul] at h1Z;linarith
   · right
     refine mem_filter.mpr ⟨hqS,w,hw_mem,hw1_pr,hw2_pr,hw12,?_⟩
     have h2Z:((q*(q-p)-p:ℕ):ℤ)=((w.1*w.2:ℕ):ℤ):=by exact_mod_cast h2
     rw [Nat.cast_sub hlow,Nat.cast_mul,Nat.cast_sub hpq,Nat.cast_mul] at h2Z;linarith
 have hE_card:(E.card:ℝ)≤(Cp+Cm)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by
   have h1:E.card≤Epos.card+Eneg.card:=(card_le_card hE_sub).trans (card_union_le _ _)
   have h1R:(E.card:ℝ)≤(Epos.card:ℝ)+(Eneg.card:ℝ):=by exact_mod_cast h1
   have hp_b:=hEp m hm_Np
   have hm_b:=hEm m hm_Nm
   dsimp only at hp_b hm_b
   have hsum:(Cp+Cm)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6 =Cp*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6 +Cm*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6:=by ring
   linarith
 have hX_pos:(0:ℝ)<(X:ℝ):=by positivity
 have hB_pos:0<B:=by positivity
 have hm_gt_B2:B^2<(m:ℝ):=by
   have h1:B^2≤(Nat.ceil (B^2):ℝ):=Nat.le_ceil _
   have h2:(Nat.ceil (B^2):ℝ)+4≤(m:ℝ):=by exact_mod_cast hm_B
   linarith
 have hsqrt_gt:B<Real.sqrt ((m:ℝ)+2):=by
   have h1:B^2<(m:ℝ)+2:=by linarith
   calc B=Real.sqrt (B^2):=(Real.sqrt_sq hB_pos.le).symm
     _<Real.sqrt ((m:ℝ)+2):=Real.sqrt_lt_sqrt (sq_nonneg B) h1
 have hlog_div_lt:(C:ℝ)*(Cp+Cm)*log ((m:ℝ)+2)/((m:ℝ)+1)<1:=by
   have hlog_ub:log ((m:ℝ)+2)≤2*Real.sqrt ((m:ℝ)+2) :=log_le_two_sqrt ((m:ℝ)+2) (by positivity)
   have hdenom:Real.sqrt ((m:ℝ)+2)*Real.sqrt ((m:ℝ)+2)=(m:ℝ)+2 :=Real.mul_self_sqrt (by positivity)
   have hratio:((m:ℝ)+2)≤2*((m:ℝ)+1):=by linarith
   have hnum_lt:(C:ℝ)*(Cp+Cm)*log ((m:ℝ)+2)<(m:ℝ)+1:=by
     have h1:(C:ℝ)*(Cp+Cm)*log ((m:ℝ)+2) ≤ (C:ℝ)*(Cp+Cm)*(2*Real.sqrt ((m:ℝ)+2)) :=mul_le_mul_of_nonneg_left hlog_ub (by positivity)
     have h2:2*((C:ℝ)*(Cp+Cm))<B/2:=by dsimp only [B];linarith
     have h3:(B/2)*Real.sqrt ((m:ℝ)+2)<((m:ℝ)+2)/2:=by
       have hsqrt_pos:0<Real.sqrt ((m:ℝ)+2):=sqrt_pos.mpr (by positivity)
       nlinarith
     have h4:((m:ℝ)+2)/2≤(m:ℝ)+1:=by linarith
     have hsqrt_pos:0<Real.sqrt ((m:ℝ)+2):=sqrt_pos.mpr (by positivity)
     nlinarith
   exact (div_lt_one (by positivity:(0:ℝ)<(m:ℝ)+1)).mpr hnum_lt
 have hreal_lt:((C*(m+1)^5*E.card:ℕ):ℝ)<(X:ℝ):=by
   have hcast:((C*(m+1)^5*E.card:ℕ):ℝ)=(C:ℝ)*((m:ℝ)+1)^5*(E.card:ℝ):=by push_cast;ring
   rw [hcast]
   calc (C:ℝ)*((m:ℝ)+1)^5*(E.card:ℝ)
       ≤ (C:ℝ)*((m:ℝ)+1)^5*((Cp+Cm)*(X:ℝ)*log ((m:ℝ)+2)/((m:ℝ)+1)^6) :=mul_le_mul_of_nonneg_left hE_card (by positivity)
     _=((C:ℝ)*(Cp+Cm)*log ((m:ℝ)+2)/((m:ℝ)+1))*(X:ℝ):=by
         have hne:((m:ℝ)+1)≠0:=by positivity
         field_simp
     _<1*(X:ℝ):=mul_lt_mul_of_pos_right hlog_div_lt hX_pos
     _=(X:ℝ):=one_mul _
 exact_mod_cast hreal_lt
end H2Assembly
theorem OMA.solution : OMA.R_oeis_a180481_R2.H2 := by
  obtain ⟨C_K, hCK_pos, h_kloo⟩ := KloostermanHelper.kloosterman_bound
  obtain ⟨C_div, hCdiv_pos, h_div⟩ := KloostermanHelper.divisors_card_le_rpow
  obtain ⟨C_err, hCerr_pos, h_sl2⟩ := SL2CountHelper.sl2_congruence_count
    KloostermanHelper.ramanujan_bound C_K hCK_pos h_kloo
    KloostermanHelper.interval_fourier_sum_bound
    KloostermanHelper.interval_fourier_gcd_bound
    KloostermanHelper.interval_fourier_gcd_one_bound
    C_div hCdiv_pos h_div
  have ⟨hcM_lb, hcM_ub⟩ := SL2CountHelper.cMoebius_bounds
  have hcM_pos : (0 : ℝ) < SL2CountHelper.cMoebius := by linarith
  refine H2Assembly.H2_from_half_bounds ?_
  intro p hp hp300 σ hσ
  refine H2Assembly.half_E_card_bound p hp hp300 σ hσ
    SL2CountHelper.cMoebius C_err hcM_pos hcM_ub hCerr_pos
    (DensityHelper.bqf_box_reduction p hp hp300 σ hσ)
    (fun r _ => DensityHelper.sl2_card_prime r)
    ?_
    SL2CountHelper.small_c_bound
    h_sl2
    MertensHelper.sum_prime_inv_ge
    (fun D hDpos hD4 hp2 hpd hp2d => MertensHelper.sum_prime_jacobi_div_bound D hDpos hD4 p hp hp2 hpd hp2d)
    MertensHelper.selberg_rankin_lower_bound
  intro A B C hA hdisc r hr hrp hrA
  have hloc := DensityHelper.local_density_bound p hp hp300 σ hσ A B C hA hdisc r hrp hrA
  have hcard_eq : H2Assembly.badCount (H2Assembly.badModLocal p σ A B C) r =
      ((DensityHelper.SL2 r).filter (DensityHelper.badMod p σ A B C r)).card := by
    unfold H2Assembly.badCount
    rw [dif_pos (Fact.out : r.Prime).pos]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    rfl
  have hsl2_eq : (H2Assembly.SL2Mod r).card = (DensityHelper.SL2 r).card := rfl
  dsimp only at hloc ⊢
  rw [hcard_eq, hsl2_eq]
  exact hloc
