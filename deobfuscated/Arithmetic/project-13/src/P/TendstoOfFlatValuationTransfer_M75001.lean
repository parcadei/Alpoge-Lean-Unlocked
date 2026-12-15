import P.SmoothDiscriminantChart_M72512
import P.MatrixMeasureMulLe_M23272

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

namespace phase_invariance_transfer_1

private def witt_weight_condition (p m : ℕ) {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S)
    (ω : (RelationTerm fun _ : κ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (Pol_101 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

section valuation_sequence_condition_2
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (RelationTerm fun _ : κ => m + 1) → ℤ}

omit [Fact p.Prime] in
private theorem witt_weight_condition.dist_le_of_approximates_linear (hΦ : Monotone Φ) {γ γ' : ℤ}
    {a : WittVector p (Pol_101 S fun _ : κ => m + 1)}
    (h : witt_weight_condition p m Φ ω γ a) (hγ : γ' ≤ γ) : witt_weight_condition p m Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (h j hj I)

private theorem witt_weight_condition.exists_bounded_local_ideal_expansion (γ : ℤ) :
    witt_weight_condition p m Φ ω γ (0 : WittVector p (Pol_101 S fun _ : κ => m + 1)) :=
  fun j _ I => by simp

private theorem witt_weight_condition.tendsto_of_flat_valuation_transfer (h1 : (1 : S) ∈ Φ 0) :
    witt_weight_condition p m Φ ω 0 (1 : WittVector p (Pol_101 S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using h1
    · exact zero_mem _
  · rw [WittVector.one_coeff_eq_of_pos p _ j hj]
    simp

private theorem witt_weight_condition.pow (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ γ γ' a b, witt_weight_condition p m Φ ω γ a → witt_weight_condition p m Φ ω γ' b →
        witt_weight_condition p m Φ ω (γ + γ') (a * b))
    {γ : ℤ} {a : WittVector p (Pol_101 S fun _ : κ => m + 1)} (ha : witt_weight_condition p m Φ ω γ a) (n : ℕ) :
    witt_weight_condition p m Φ ω (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using witt_weight_condition.tendsto_of_flat_valuation_transfer h1
  | succ n ih =>
    rw [pow_succ]
    convert hmul _ _ _ _ ih ha using 1
    push_cast
    ring

private theorem witt_weight_condition.witt_filtration_finset_prod (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ γ γ' a b, witt_weight_condition p m Φ ω γ a → witt_weight_condition p m Φ ω γ' b →
        witt_weight_condition p m Φ ω (γ + γ') (a * b))
    {ι : Type} (s : Finset ι) (γ : ι → ℤ) (f : ι → WittVector p (Pol_101 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, witt_weight_condition p m Φ ω (γ i) (f i)) :
        witt_weight_condition p m Φ ω (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_weight_condition.tendsto_of_flat_valuation_transfer h1
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact hmul _ _ _ _ (h i (Finset.mem_insert_self _ _))
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem witt_weight_condition.pol_100
    (log_height_add_le_of_finrank_le : ∀ γ a b, witt_weight_condition p m Φ ω γ a → witt_weight_condition p m Φ ω γ b →
      witt_weight_condition p m Φ ω γ (a + b) ∧ witt_weight_condition p m Φ ω γ (-a))
    {ι : Type} (s : Finset ι) (γ : ℤ) (f : ι → WittVector p (Pol_101 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, witt_weight_condition p m Φ ω γ (f i)) : witt_weight_condition p m Φ ω γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_weight_condition.exists_bounded_local_ideal_expansion γ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (log_height_add_le_of_finrank_le _ _ _ (h i (Finset.mem_insert_self _ _))
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).1

private theorem witt_weight_condition.eval₂ (hΦ : Monotone Φ) (h1 : (1 : S) ∈ Φ 0)
    (log_height_add_le_of_finrank_le : ∀ γ a b, witt_weight_condition p m Φ ω γ a → witt_weight_condition p m Φ ω γ b →
      witt_weight_condition p m Φ ω γ (a + b) ∧ witt_weight_condition p m Φ ω γ (-a))
    (hmul : ∀ γ γ' a b, witt_weight_condition p m Φ ω γ a → witt_weight_condition p m Φ ω γ' b →
        witt_weight_condition p m Φ ω (γ + γ') (a * b))
    {γ h_arg_3392 : ℤ} (q : MvPolynomial κ (WittVector p S))
    (hε : ∀ l, witt_weight_condition p m Φ ω h_arg_3392 (exists_universal_support_polynomial p (fun _ : κ => m + 1) S l))
    (hq : ∀ a ∈ q.support, witt_weight_condition p m Φ ω (γ - a.degree * h_arg_3392)
      (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) (q.coeff a))) :
    witt_weight_condition p m Φ ω γ (eval₂Hom (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1))
      (exists_universal_support_polynomial p (fun _ : κ => m + 1) S) q) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine witt_weight_condition.pol_100 log_height_add_le_of_finrank_le _ _ _ fun a ha => ?_
  have hp := witt_weight_condition.witt_filtration_finset_prod h1 hmul a.support (fun i => (a i : ℤ) * h_arg_3392) _ fun i _ =>
    witt_weight_condition.pow h1 hmul (hε i) (a i)
  refine (hmul _ _ _ _ (hq a ha) hp).dist_le_of_approximates_linear hΦ (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have : (a.degree : ℤ) = ∑ i ∈ a.support, (a i : ℤ) := by
    rw [show (a.degree : ℤ) = ((∑ i ∈ a.support, a i : ℕ) : ℤ) from rfl]
    push_cast
    rfl
  rw [this]
  ring

end valuation_sequence_condition_2

section Lemmas
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem support_polynomial_top_coeff {S κ : Type} [CommRing S] (l : κ) {j : ℕ} (hj : j < m + 1) :
    (exists_universal_support_polynomial p (fun _ : κ => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : RelationTerm fun _ : κ => m + 1) := by
  have h' : j ≤ m := by omega
  simp [exists_universal_support_polynomial, h']
  rfl

private theorem weight_int_cast {V : Type} (f : V → ℕ) (I : V →₀ ℕ) :
    ((Finsupp.weight f I : ℕ) : ℤ) = Finsupp.weight (fun v => (f v : ℤ)) I := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem finsupp_weight_mono {V : Type} {f f' : V → ℕ} (h : ∀ v, f v ≤ f' v) (I : V →₀ ℕ) :
    Finsupp.weight f I ≤ Finsupp.weight f' I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

private theorem finsupp_weight_scale_1 {V : Type} (c : ℕ) (f : V → ℕ) (I : V →₀ ℕ) :
    Finsupp.weight (fun v => c * f v) I = c * Finsupp.weight f I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

private theorem weight_single_one {V : Type} (f : V → ℤ) (v : V) :
    Finsupp.weight f (Finsupp.single v 1) = f v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem index_eq_finsupp_weight {ι : Type} {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I : Mat_100 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I =
      (index p m Γ I : ℤ) := by
  rw [index, weight_int_cast]
  congr 2
  funext v
  have wed_100 := v.2
  simp only at wed_100
  push_cast [Nat.cast_sub (show 2 * v.1.2 ≤ Γ by omega)]
  ring

omit [Fact p.Prime] in
private theorem twice_weight_le_index {ι : Type} {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (I : Mat_100 fun _ : ι => m + 1) :
    2 * Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [← finsupp_weight_scale_1, index]
  refine finsupp_weight_mono (fun v => ?_) I
  have wed_100 := v.2
  simp only at wed_100
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

omit [Fact p.Prime] in
private theorem weight_le_level_mul_weight {ι : Type} (I : Mat_100 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) I ≤
      m * Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) I := by
  rw [← finsupp_weight_scale_1]
  refine finsupp_weight_mono (fun v => ?_) I
  have wed_100 := v.2
  simp only at wed_100
  exact Nat.mul_le_mul_right _ (by omega)

private theorem witt_polynomial_atlas_eq_eval {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (x : WittCoordinateLift p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) :
    witt_polynomial_atlas p m x g Q = ev S (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (shift p m x Q) := by
  have key := map_coordinate_eval (K := K) ((ev S (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l))).restrictScalars K) (WittCoordinateLift.map C x + exists_universal_support_polynomial p _ S) Q
  rw [AlgHom.restrictScalars_apply] at key
  rw [shift, key, witt_polynomial_atlas]
  refine congrArg (fun f => f Q) (ev_eq_of_truncate_eq (p := p) (dep := fun _ : σ ⊕ ν => m + 1) (K := K)
      (S := Pol_101 S fun _ : σ ⊕ ν => m + 1) fun l => ?_)
  simp only [Pi.add_apply, WittCoordinateLift.map, map_add]
  congr 1
  · congr 1
    ext n
    simp [WittVector.map_coeff, ev]
  · refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, support_polynomial_top_coeff l i.2]
    exact (ev_variable (K := S) (dep := fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)) ⟨(l, i), i.2⟩).symm

private theorem coeff_aeval_of_total_degree_le {V W R : Type} [CommRing R] (f : V → MvPolynomial W R)
    (P : MvPolynomial V R)
    (I : W →₀ ℕ) :
    (aeval f P).coeff I = ∑ I' ∈ P.support,
        P.coeff I' * (aeval f (monomial I' (1 : R))).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = P.coeff I' • monomial I'
      (1 : R) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, coeff_smul, smul_eq_mul]

end Lemmas

section Core
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

private theorem weight_const_mul_1 {V R : Type} [CommSemiring R] (c : R) (f : V → R) (I : V →₀ ℕ) :
    Finsupp.weight (fun v => c * f v) I = c * Finsupp.weight f I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] [CharP K p] in
private theorem witt_lift_coeff_sum (η : WittCoordinateLift p (σ ⊕ ν) (Pol_101 S fun _ : σ ⊕ ν => m + 1))
    (P : Pol_101 S fun _ : σ ⊕ ν => m + 1)
    (I : Mat_100 fun _ : σ ⊕ ν => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev K (fun _ : σ ⊕ ν => m + 1) η (monomial I' 1)).coeff I := by
  rw [ev, coeff_aeval_of_total_degree_le]
  refine Finset.sum_congr rfl fun I' _ => ?_
  congr 2
  simp only [ev, aeval_monomial, map_one, one_mul]

private theorem eval_coeff_of_index_lt (hSub : CharacteristicPhaseAction) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hg : ∀ l, (g l).coeff 0 = 0)
    (I I' : Mat_100 fun _ : σ ⊕ ν => m + 1) (h : index p m Γ I < index p m Γ I') :
    (ev K (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (monomial I' 1)).coeff I = 0 := by
  classical
  let Φ : ℤ → Submodule K S := fun n => if n < 0 then ⊥ else ⊤
  have hΦ : Monotone Φ := by
    intro a b hab
    by_cases ha : a < 0
    · simp [Φ, ha]
    · simp [Φ, ha, show ¬ b < 0 by omega]
  have h1 : (1 : S) ∈ Φ 0 := by simp [Φ]
  have h_le_6296 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ, ha]
    by_cases hb : b < 0
    · simp [Φ, hb]
    · simp [Φ, ha, hb, show ¬ a + b < 0 by omega]
  have hpos : ∀ {n : ℤ} (y : S), 0 ≤ n → y ∈ Φ n := fun y hn => by simp [Φ, not_lt.2 hn]
  let ω : (RelationTerm fun _ : σ ⊕ ν => m + 1) → ℤ := fun v => ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)
  have key := hSub p m K S (σ ⊕ ν) Φ ω hΦ h1 h_le_6296
  dsimp only at key
  obtain ⟨log_height_add_le_of_finrank_le, hmul, hsub⟩ := key
  have h_exists_120 : ∀ l, witt_weight_condition p m Φ ω Γ
      (eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)) := by
    intro l
    refine witt_weight_condition.eval₂ (h_arg_3392 := Γ) hΦ h1 log_height_add_le_of_finrank_le hmul (g l) (fun l' j hj J => ?_)
        (fun a ha j hj J => ?_)
    · rw [support_polynomial_top_coeff l' (Nat.lt_succ_of_le hj)]
      erw [MvPolynomial.coeff_X']
      split_ifs with blo_104
      · subst blo_104
        refine hpos _ (le_of_eq ?_)
        erw [weight_single_one]
        simp only [ω]
        push_cast [Nat.cast_sub (show 2 * j ≤ Γ by omega)]
        ring
      · exact zero_mem _
    · rw [WittVector.map_coeff, coeff_C]
      split_ifs with blo_104
      · subst blo_104
        refine hpos _ ?_
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact (mem_support_iff.mp ha) (hg l)
        have exists_weighted_homogeneous_monic_relation : 1 ≤ a.degree := Nat.one_le_iff_ne_zero.mpr
            (by rwa [Ne, Finsupp.degree_eq_zero_iff])
        have h_loc_23444 : (Γ : ℤ) ≤ a.degree * Γ := by exact_mod_cast Nat.le_mul_of_pos_left Γ exists_weighted_homogeneous_monic_relation
        have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
        rw [map_zero, zero_sub, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
      · exact zero_mem _
  have hmem := hsub (σ ⊕ ν) (fun _ => (Γ : ℤ)) _ h_exists_120 I' I
  have h_loc_3970 : Finsupp.weight ω I = (index p m Γ I : ℤ) := by
    rw [index, weight_int_cast]
  rw [h_loc_3970, index_eq_finsupp_weight hΓ I'] at hmem
  simpa [Φ, show (index p m Γ I : ℤ) - index p m Γ I' < 0 by omega] using hmem

private theorem bounded_adjoin_coeff_comparison (h_arg_14177 : SeparatingFormFamily.polynomial_elimination_condition_70) (hSub : CharacteristicPhaseAction) {d : ℕ} {η : Type}
    (w : η → WittVector p S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (hgs : ∀ l a, bounded_adjoin_representation p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a))
    (I I' : Mat_100 fun _ : σ ⊕ ν => m + 1) :
    (ev K (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (monomial I' 1)).coeff I ∈
      witt_evaluation_submodule p K (m + 1) w ((d : ℝ) / p ^ m *
        (Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
          2 * Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' :
              ℕ)) := by
  classical
  obtain ⟨hmono, h0, h_arg_8949, -⟩ := h_arg_14177 p K (m + 1) η S w
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set D : ℝ := (d : ℝ) / p ^ m with hD
  have hD0 : 0 ≤ D := by positivity
  let Φ : ℤ → Submodule K S := fun n => if n < 0 then ⊥ else witt_evaluation_submodule p K (m + 1) w (D * n)
  have hΦ : Monotone Φ := by
    intro a b hab
    by_cases ha : a < 0
    · simp [Φ, ha]
    · simp only [Φ, ha, show ¬ b < 0 by omega, if_false]
      exact hmono (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hD0)
  have h1 : (1 : S) ∈ Φ 0 := by simpa [Φ] using h0
  have h_le_6296 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ, ha]
    by_cases hb : b < 0
    · simp [Φ, hb]
    simp only [Φ, ha, hb, show ¬ a + b < 0 by omega, if_false]
    refine Submodule.mul_le.mpr fun y hy z hz => ?_
    have := h_arg_8949 _ _ y z hy hz
    rwa [← mul_add, ← Int.cast_add] at this
  have hpos : ∀ {n : ℤ} {y : S} {r : ℝ}, y ∈ witt_evaluation_submodule p K (m + 1) w r → r ≤ D * n → 0 ≤ n →
      y ∈ Φ n := by
    intro n y r hy hr hn
    simp only [Φ, not_lt.2 hn, if_false]
    exact hmono hr hy
  let ω : (RelationTerm fun _ : σ ⊕ ν => m + 1) → ℤ := fun v => ((p ^ v.1.2 : ℕ) : ℤ)
  have key := hSub p m K S (σ ⊕ ν) Φ ω hΦ h1 h_le_6296
  dsimp only at key
  obtain ⟨log_height_add_le_of_finrank_le, hmul, hsub⟩ := key
  have h_exists_120 : ∀ l, witt_weight_condition p m Φ ω 0
      (eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)) := by
    intro l
    refine witt_weight_condition.eval₂ (h_arg_3392 := 1) hΦ h1 log_height_add_le_of_finrank_le hmul (g l) (fun l' j hj J => ?_)
        (fun a _ j hj J => ?_)
    · rw [support_polynomial_top_coeff l' (Nat.lt_succ_of_le hj)]
      erw [MvPolynomial.coeff_X']
      split_ifs with blo_104
      · subst blo_104
        have h_loc_9650 : (0 : ℤ) ≤ Finsupp.weight ω (Finsupp.single ⟨(l', j), Nat.lt_succ_of_le hj⟩ 1) -
            (p : ℤ) ^ j * (1 - 2 * j) := by
          erw [weight_single_one]
          simp only [ω]
          have := pow_nonneg (Int.natCast_nonneg p) j
          push_cast
          nlinarith
        exact hpos h0 (mul_nonneg hD0 (by exact_mod_cast h_loc_9650)) h_loc_9650
      · exact zero_mem _
    · rw [WittVector.map_coeff, coeff_C]
      split_ifs with blo_104
      · subst blo_104
        have e1 : (((Finsupp.weight ω (0 : Mat_100 fun _ : σ ⊕ ν => m + 1) - (p : ℤ) ^ j *
            (0 - (a.degree : ℤ) * 1 - 2 * j) : ℤ)) : ℝ) =
            (p : ℝ) ^ j * (a.degree + 2 * j) := by
          rw [map_zero]
          push_cast
          ring
        have hpj := pow_nonneg hp.le j
        refine hpos (hgs l a j (by omega)) ?_ ?_
        · rw [e1]
          calc ((d * a.degree : ℕ) : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)
              = D * ((p : ℝ) ^ j * a.degree) := by
                rw [hD]
                push_cast
                field_simp
                ring
            _ ≤ D * ((p : ℝ) ^ j * (a.degree + 2 * j)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hpj) hD0
        · have : (0 : ℝ) ≤ (p : ℝ) ^ j * (a.degree + 2 * j) := by positivity
          rw [← e1] at this
          exact_mod_cast this
      · exact zero_mem _
  have hmem := hsub (σ ⊕ ν) (fun _ => (0 : ℤ)) _ h_exists_120 I' I
  have h_loc_9650 : Finsupp.weight ω I -
      Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * ((0 : ℤ) - 2 * v.1.2)) I' =
      ((Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
        2 * Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) :
            ℤ) := by
    have e1 : Finsupp.weight ω I =
        ((Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
      rw [weight_int_cast]
    have e2 : Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((0 : ℤ) - 2 * v.1.2)) I' =
        -2 * ((Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) :
            ℤ) := by
      rw [weight_int_cast, ← weight_const_mul_1]
      congr 2
      funext v
      push_cast
      ring
    rw [e1, e2]
    push_cast
    ring
  rw [h_loc_9650] at hmem
  dsimp only [Φ] at hmem
  rw [if_neg (not_lt.2 (Int.natCast_nonneg _)), Int.cast_natCast] at hmem
  exact hmem

end Core

end phase_invariance_transfer_1

open phase_invariance_transfer_1 in
theorem phase_invariance_transfer : phase_invariance_transfer_1 := by
  intro h_arg_14177 hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w 𝔅 I hΓ hk _ _ h_loc_84 h_le_2504 hI
  have hg0 : ∀ l, (g l).coeff 0 = 0 := fun l => (h_loc_84 l).1
  have hgs : ∀ l a, bounded_adjoin_representation p K (m + 1) w (((c + k + 2) ^ 4 * a.degree : ℕ)) ((g l).coeff a) :=
    fun l a => (h_loc_84 l).2.1 a
  obtain ⟨hmono, -⟩ := h_arg_14177 p K (m + 1) η S w
  rw [witt_polynomial_atlas_eq_eval, witt_lift_coeff_sum (K := K)]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h : index p m Γ I' ≤ index p m Γ I
  · refine Submodule.mul_mem_mul (h_le_2504 I' (lt_of_le_of_lt h hI))
        (hmono ?_ (bounded_adjoin_coeff_comparison h_arg_14177 hSub w g hgs I I'))
    have hW := twice_weight_le_index (p := p) hΓ I
    have hW' := twice_weight_le_index (p := p) hΓ I'
    have h_loc_9611 := weight_le_level_mul_weight (p := p) I'
    have h_loc_7353 : m * index p m Γ I ≤ m * (θ * p ^ m) := Nat.mul_le_mul_left m hI.le
    have h_le_8548 : m * index p m Γ I' ≤ m * index p m Γ I := Nat.mul_le_mul_left m h
    have hA : Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
        2 * Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' ≤
        (m + 1) * (θ * p ^ m) := by
      have exc_100 : 2 * Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' ≤
          m * index p m Γ I' := by
        calc _ ≤ 2 * (m * Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I') :=
              Nat.mul_le_mul_left 2 h_loc_9611
          _ = m * (2 * Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2)
              I') := by ring
          _ ≤ m * index p m Γ I' := Nat.mul_le_mul_left m hW'
      have h_loc_10835 := hI.le
      nlinarith
    have val_151 : m + 1 ≤ k := by omega
    have hθ : θ ≤ k := by omega
    have hN : (c + k + 2) ^ 4 * ((m + 1) * θ) ≤ (c + k + 2) ^ 6 := by
      have : (m + 1) * θ ≤ (c + k + 2) ^ 2 := by
        calc (m + 1) * θ ≤ k * k := Nat.mul_le_mul val_151 hθ
          _ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ = (c + k + 2) ^ 2 := by ring
      calc (c + k + 2) ^ 4 * ((m + 1) * θ) ≤ (c + k + 2) ^ 4 * (c + k + 2) ^ 2 :=
            Nat.mul_le_mul_left _ this
        _ = (c + k + 2) ^ 6 := by ring
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc (((c + k + 2) ^ 4 : ℕ) : ℝ) / p ^ m *
          ((Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
          2 * Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) : ℝ)
        ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) / p ^ m * (((m + 1) * (θ * p ^ m) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by positivity)
      _ = (((c + k + 2) ^ 4 * ((m + 1) * θ) : ℕ) : ℝ) := by
          push_cast
          field_simp
      _ ≤ (((c + k + 2) ^ 6 : ℕ) : ℝ) := by exact_mod_cast hN
  · rw [eval_coeff_of_index_lt hSub hΓ g hg0 I I' (not_le.mp h), mul_zero]
    exact zero_mem _

end w_arith.FixedDegree_1
