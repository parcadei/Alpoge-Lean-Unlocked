import P.SmoothDiscriminantChart_M72512
import P.ExistsChartForParameterFiber_M12801
import P.MatrixMeasureMulLe_M23272

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

namespace invariant_family_reduction

section Graded
variable {A ι : Type} [CommRing A] {Φ : ℕ → AddSubgroup A}

private def coeff_filtration_condition (Φ : ℕ → AddSubgroup A) (e : ℕ) (q : MvPolynomial ι A) : Prop :=
  ∀ a, q.coeff a ∈ Φ e

private theorem coeff_filtration_mono (hmono : Monotone Φ) {e e' : ℕ} (h : e ≤ e')
    {q : MvPolynomial ι A} (hq : coeff_filtration_condition Φ e q) : coeff_filtration_condition Φ e' q :=
  fun a => hmono h (hq a)

private theorem constant_coeff_filtration {e : ℕ} {r : A} (hr : r ∈ Φ e) :
    coeff_filtration_condition Φ e (C r : MvPolynomial ι A) := by
  intro a
  classical
  rw [coeff_C]
  split_ifs
  · exact hr
  · exact zero_mem _

private theorem coeff_filtration_variable (hmono : Monotone Φ) (bounded_field_representation_one : (1 : A) ∈ Φ 0) (e : ℕ)
    (l : ι) : coeff_filtration_condition Φ e (X l : MvPolynomial ι A) := by
  classical
  intro a
  rw [coeff_X]
  split_ifs
  · exact hmono (Nat.zero_le e) bounded_field_representation_one
  · exact zero_mem _

private theorem coeff_filtration_add {e : ℕ} {q r : MvPolynomial ι A} (hq : coeff_filtration_condition Φ e q)
    (hr : coeff_filtration_condition Φ e r) : coeff_filtration_condition Φ e (q + r) :=
  fun a => by simpa using add_mem (hq a) (hr a)

private theorem coeff_filtration_sub {e : ℕ} {q r : MvPolynomial ι A} (hq : coeff_filtration_condition Φ e q)
    (hr : coeff_filtration_condition Φ e r) : coeff_filtration_condition Φ e (q - r) :=
  fun a => by rw [coeff_sub]; exact sub_mem (hq a) (hr a)

private theorem coeff_filtration_sum {e : ℕ} {β : Type} (s : Finset β) (f : β → MvPolynomial ι A)
    (h : ∀ b ∈ s, coeff_filtration_condition Φ e (f b)) : coeff_filtration_condition Φ e (∑ b ∈ s, f b) :=
  fun a => by rw [coeff_sum]; exact sum_mem fun b hb => h b hb a

private theorem coeff_filtration_mul (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {e e' : ℕ} {q r : MvPolynomial ι A} (hq : coeff_filtration_condition Φ e q) (hr : coeff_filtration_condition Φ e' r) :
    coeff_filtration_condition Φ (e + e') (q * r) := by
  classical
  intro a
  rw [coeff_mul]
  exact sum_mem fun u _ => hmul _ _ _ _ (hq _) (hr _)

private theorem coeff_filtration_one (bounded_field_representation_one : (1 : A) ∈ Φ 0) : coeff_filtration_condition Φ 0 (1 : MvPolynomial ι A) := by
  rw [← C_1]
  exact constant_coeff_filtration bounded_field_representation_one

private theorem coeff_filtration_pow (bounded_field_representation_one : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {e : ℕ}
    {q : MvPolynomial ι A} (hq : coeff_filtration_condition Φ e q) (n : ℕ) : coeff_filtration_condition Φ (n * e) (q ^ n) := by
  induction n with
  | zero => simpa using coeff_filtration_one bounded_field_representation_one
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeff_filtration_mul hmul ih hq

private theorem coeff_filtration_prod (bounded_field_representation_one : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → MvPolynomial ι A) (d : β → ℕ)
    (h : ∀ b ∈ s, coeff_filtration_condition Φ (d b) (f b)) :
    coeff_filtration_condition Φ (∑ b ∈ s, d b) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_filtration_one bounded_field_representation_one
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact coeff_filtration_mul hmul (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem prod_mem_filtration (bounded_field_representation_one : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → A) (d : β → ℕ) (h : ∀ b ∈ s, f b ∈ Φ (d b)) :
    ∏ b ∈ s, f b ∈ Φ (∑ b ∈ s, d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_field_representation_one
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hmul _ _ _ _ (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem two_sided_phase_product_identity (bounded_field_representation_one : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) : N.det ∈ Φ (card ι * e) := by
  rw [Matrix.det_apply]
  refine sum_mem fun τ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := prod_mem_filtration bounded_field_representation_one hmul Finset.univ (fun i => N (τ i) i) (fun _ => e) fun i _ => h _ _
  simpa [Finset.sum_const, Finset.card_univ] using this

private theorem adjugate_mem_filtration (hmono : Monotone Φ) (bounded_field_representation_one : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) (i j : ι) :
    N.adjugate i j ∈ Φ (card ι * e) := by
  rw [Matrix.adjugate_apply]
  refine two_sided_phase_product_identity bounded_field_representation_one hmul _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact hmono (Nat.zero_le e) bounded_field_representation_one
    · exact zero_mem _
  · exact h a b

end Graded

section Expansion
variable {A ι : Type} [CommRing A] (x : ι → A)

private theorem coeff_mul_const_add_var (P : MvPolynomial ι A) (a : A) (n : ι) (m : ι →₀ ℕ) :
    (P * (C a + X n)).coeff m = P.coeff m * a + (P * X n).coeff m := by
  have h1 : (P * C a).coeff m = P.coeff m * a := by rw [mul_comm, coeff_C_mul, mul_comm]
  rw [mul_add]
  simp [h1]

private theorem coeff_zero_translate (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff 0 = eval x F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    rw [map_mul, aeval_X, coeff_mul_const_add_var, hf, coeff_mul_X']
    simp [mul_comm]

private theorem linear_coeff_translate_eq_partial (j : ι) (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff (Finsupp.single j 1) = eval x (pderiv j F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have eva_108 : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [coeff_C, eva_108]
  | add f g hf hg => rw [map_add, map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    have hsum : ((aeval fun l => C (x l) + X l) f * (C (x n) + X n)).coeff (Finsupp.single j 1) =
        ((aeval fun l => C (x l) + X l) f).coeff (Finsupp.single j 1) * x n +
          ((aeval fun l => C (x l) + X l) f * X n).coeff (Finsupp.single j 1) := by
      exact coeff_mul_const_add_var _ _ _ _
    rw [map_mul, aeval_X, hsum, hf, coeff_mul_X', pderiv_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hn : n = j
    · subst hn
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self]
      rw [coeff_zero_translate, pderiv_X_self, map_one, mul_one]
    · have hn' : n ∉ (Finsupp.single j 1).support := by simp [hn]
      simp only [hn', ↓reduceIte]
      rw [pderiv_X_of_ne hn, map_zero, mul_zero, add_zero]

private theorem translated_coeff_filtration {Φ : ℕ → AddSubgroup A}
    (hmono : Monotone Φ) (bounded_field_representation_one : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {c k : ℕ}
    (hx : ∀ l, x l ∈ Φ c) (F : MvPolynomial ι A) (hF : ∀ a, F.coeff a ∈ Φ 0)
    (exists_weighted_homogeneous_monic_relation : ∀ b ∈ F.support, (b.sum fun _ e => e) ≤ k) :
    coeff_filtration_condition Φ (c * k) (aeval (fun l => C (x l) + X l) F) := by
  classical
  have hl : ∀ l, coeff_filtration_condition Φ c (C (x l) + X l : MvPolynomial ι A) :=
    fun l => coeff_filtration_add (constant_coeff_filtration (hx l)) (coeff_filtration_variable hmono bounded_field_representation_one c l)
  rw [F.as_sum, map_sum]
  refine coeff_filtration_sum _ _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have height_bound_prod := coeff_filtration_prod bounded_field_representation_one hmul b.support (fun i => (C (x i) + X i) ^ b i)
    (fun i => b i * c) fun i _ => coeff_filtration_pow bounded_field_representation_one hmul (hl i) _
  have hsum : ∑ i ∈ b.support, b i * c ≤ c * k := by
    rw [← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (exists_weighted_homogeneous_monic_relation b hb)
  exact coeff_filtration_mono hmono (by omega) (coeff_filtration_mul hmul (constant_coeff_filtration (hF b)) height_bound_prod)

end Expansion

private theorem boa_100 {p : ℕ} {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ} {w : η → WittVector p S} (hmono : Monotone (witt_evaluation_submodule p K n w))
    {c c' : ℝ} (h : c ≤ c') {a : WittVector p S} (ha : bounded_adjoin_representation p K n w c a) :
    bounded_adjoin_representation p K n w c' a :=
  fun j hj => hmono (by gcongr) (ha j hj)

private def bounded_adjoin_induction (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (n : ℕ) (w : η → WittVector p S) (hmono : Monotone (witt_evaluation_submodule p K n w))
    (house_zero_2 : bounded_adjoin_representation p K n w 0 0)
    (log_height_add_le_of_finrank_le : ∀ (c : ℕ) a b, bounded_adjoin_representation p K n w c a → bounded_adjoin_representation p K n w c b →
      bounded_adjoin_representation p K n w c (a + b) ∧ bounded_adjoin_representation p K n w c (-a)) (e : ℕ) :
    AddSubgroup (WittVector p S) where
  carrier := {a | bounded_adjoin_representation p K n w e a}
  add_mem' ha hb := (log_height_add_le_of_finrank_le e _ _ ha hb).1
  zero_mem' := boa_100 hmono (Nat.cast_nonneg e) house_zero_2
  neg_mem' ha := (log_height_add_le_of_finrank_le e _ _ ha ha).2

private theorem geometric_recurrence_bound (c k : ℕ) : 3 * (c + c * k + k * (c * k)) ≤ (c + k + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h3 : 3 ≤ c + k + 2 := by omega
    have hc1 : c ≤ c + k + 2 := by omega
    have hk : (k + 1) ^ 2 ≤ (c + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 3 * (c + c * k + k * (c * k)) ≤ 3 * c * (k + 1) ^ 2 := by nlinarith [Nat.zero_le (c * k)]
      _ ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h3 hc1) hk
      _ = (c + k + 2) ^ 4 := by ring

end invariant_family_reduction

open invariant_family_reduction in
theorem reduce_invariant_family : invariant_family_reduction := by
  intro hlo_136 hinv p _ m c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x w hcard hρ hx blo_104
  obtain ⟨h_arg_14087, h_arg_3232, -, -, hint, h_arg_469, h_arg_10141, -⟩ := hlo_136 p K (m + 1) η S w
  have house_zero_2 : bounded_adjoin_representation p K (m + 1) w 0 0 := by simpa using hint 0
  let Φ := bounded_adjoin_induction p K (m + 1) w h_arg_14087 house_zero_2 h_arg_469
  have hmono : Monotone Φ := fun a b hab y hy =>
    boa_100 h_arg_14087 (by exact_mod_cast hab) hy
  have bounded_field_representation_one : (1 : WittVector p S) ∈ Φ 0 := by
    change bounded_adjoin_representation p K (m + 1) w ((0 : ℕ) : ℝ) 1
    simpa using hint 1
  have hmul : ∀ a b (y z : WittVector p S), y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b) :=
    fun a b y z hy hz => h_arg_10141 a b y z hy hz
  have hx' : ∀ l, x l ∈ Φ c := hx
  have hconst : ∀ r : WittVector p K, WittVector.map (algebraMap K S) r ∈ Φ 0 := by
    intro r
    change bounded_adjoin_representation p K (m + 1) w ((0 : ℕ) : ℝ) _
    intro j _
    rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
    have := Submodule.smul_mem _ (r.coeff j) h_arg_3232
    simpa using this
  let F : ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
    fun i => MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ i, coeff_filtration_condition Φ (c * k) (aeval (fun l => C (x l) + X l) (F i)) := by
    intro i
    refine translated_coeff_filtration x hmono bounded_field_representation_one hmul hx' (F i) (fun a => ?_) fun b hb => ?_
    · rw [coeff_map]
      exact hconst _
    · exact (le_totalDegree (support_map_subset _ _ hb)).trans (hρ i)
  have com_102 : ∀ i, witt_vector_mv_polynomial_eval p K x (ρ i) = (aeval (fun l => C (x l) + X l) (F i)).coeff 0 := by
    intro i
    rw [coeff_zero_translate, eval_map]
    rfl
  have h0 : ∀ l, (witt_substitution_family p ρ x l).coeff 0 = 0 ∧
      coeff_filtration_condition Φ (c * k) (witt_substitution_family p ρ x l) := by
    rintro (s | i)
    · exact ⟨coeff_zero_X _, coeff_filtration_variable hmono bounded_field_representation_one _ _⟩
    · refine ⟨?_, ?_⟩
      · simp only [witt_substitution_family, Sum.elim_inr, coeff_sub, coeff_C, ↓reduceIte]
        rw [com_102 i, sub_self]
      · simp only [witt_substitution_family, Sum.elim_inr]
        refine coeff_filtration_sub (parabolic_lie_automorphism_exp_of_nilpotent_ad i) (constant_coeff_filtration ?_)
        rw [com_102 i]
        exact parabolic_lie_automorphism_exp_of_nilpotent_ad i 0
  let M : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) :=
    Matrix.of fun i j => (witt_substitution_family p ρ x i).coeff (Finsupp.single j 1)
  have hM : ∀ i j, M i j ∈ Φ (c * k) := fun i j => (h0 i).2 _
  have dif_105 : M.det = witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ) := by
    have h_loc_5274 : M.toBlocks₁₁ = 1 := by
      ext s s'
      simp [M, witt_substitution_family, Matrix.toBlocks₁₁, Matrix.one_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s i
      simp [M, witt_substitution_family, Matrix.toBlocks₁₂, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h_loc_5346 : M.toBlocks₂₂ =
        (witt_vector_mv_polynomial_eval p K x).mapMatrix (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) := by
      ext i j
      simp only [M, witt_substitution_family, Matrix.toBlocks₂₂, Matrix.of_apply, Sum.elim_inr,
        coeff_sub, coeff_C, RingHom.mapMatrix_apply, Matrix.map_apply]
      have eva_108 : (0 : σ ⊕ ν →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [eva_108, ↓reduceIte, sub_zero]
      rw [linear_coeff_translate_eq_partial, pderiv_map, eval_map]
      rfl
    rw [← Matrix.fromBlocks_toBlocks M, h_loc_5274, h12, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, h_loc_5346, ← RingHom.map_det]
    rfl
  obtain ⟨a', ha', h_arg_4623⟩ := blo_104.2
  let B : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) := a' • M.adjugate
  have hB : ∀ i j, B i j ∈ Φ (c + c * k + k * (c * k)) := by
    intro i j
    have := hmul _ _ _ _ h_arg_4623 (adjugate_mem_filtration hmono bounded_field_representation_one hmul M hM i j)
    exact hmono (Nat.add_le_add (Nat.le_add_right c (c * k)) (Nat.mul_le_mul_right _ hcard)) this
  have h_le_2943 : B * M = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, dif_105, mul_comm a', ha', one_smul]
  obtain ⟨g, hg⟩ := hinv (WittVector p S) (σ ⊕ ν) Φ (c + c * k + k * (c * k)) T
    (witt_substitution_family p ρ x) B hmono bounded_field_representation_one hmul
    (fun l => ⟨(h0 l).1, fun a => hmono ((Nat.le_add_left _ c).trans (Nat.le_add_right _ _))
      ((h0 l).2 a)⟩) hB h_le_2943
  refine ⟨g, fun l => ⟨(hg l).1, fun a => ?_, (hg l).2.2.1, (hg l).2.2.2⟩⟩
  exact hmono (Nat.mul_le_mul_right _ (geometric_recurrence_bound c k)) ((hg l).2.1 a)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

namespace phase_action_reduction

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem coefficient_eq_zero_of_index_le {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : Pol_101 S fun _ : κ => m + 1} (hP : P ∈ truncation_ideal p m Γ T κ S) {I : Mat_100 fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)

omit [Fact p.Prime] in
private theorem index_mono_1 {Γ : ℕ} {κ : Type} {I J : Mat_100 fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem matrix_diff_mono {κ : Type} [DecidableEq κ] {I J : Mat_100 fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : exists_ring_maps_with_nilpotent_images p I l ≤ exists_ring_maps_with_nilpotent_images p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold exists_ring_maps_with_nilpotent_images; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem coeff_mul_mem_weight_filtration {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : Pol_101 S fun _ : κ => m + 1) (J : Mat_100 fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))

private theorem eval_coeff_eq_of_coeff_eq {A S ι : Type} [CommRing A] [CommRing S]
    (c : A →+* WittVector p S)
    (x y : WittCoordinateLift p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

private theorem eval_witt_polynomial_coeff {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : WittCoordinateLift p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) f).coeff j) =
      (witt_vector_mv_polynomial_eval p K x f).coeff j := by
  set φ := Ari_102.Pri_101.PolynomialElimination_2.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have is_unit_of_matrix_base_change : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (Pol_101 K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((witt_vector_mv_polynomial_eval p K (Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (witt_vector_mv_polynomial_eval p K (Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [w_arith.exists_symplectic_action_with_shift.cartier_image_condition.witt_vector_mv_polynomial_eval, coe_eval₂Hom]
  rw [eval₂_comp_left, is_unit_of_matrix_base_change]
  refine eval_coeff_eq_of_coeff_eq _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial,
    WittVector.coeff_mk]
  split
  · rw [hφ, Ari_102.Pri_101.PolynomialElimination_2.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

private theorem eval_witt_substitution {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : WittCoordinateLift p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : AnalyticCoordinateData K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => witt_vector_mv_polynomial_eval p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact eval_witt_polynomial_coeff x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)

end phase_action_reduction

open phase_action_reduction in
theorem phase_reduction_of_specialization : polynomial_system_of_characteristic_phase → witt_eval_coeff_mem_coordinate_span →
    positive_char_specialization → polynomial_change_of_variables → phase_action_reduction := by
  intro uniform_number_field_tuple_estimate h_loc_16911 h_loc_22298 hJI special_linear hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ
      hQ h_mem_816 hx hu hg
    hI hlo_166
  obtain ⟨E, hE, hmem⟩ := h_mem_816
  set z := lift_witt_polynomial_coordinates p m x g with hz
  set U := (witt_vector_mv_polynomial_eval p K z (complement_jacobian ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI special_linear hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : witt_polynomial_atlas p m x g Q = ev K _ z Q := rfl
  set 𝔐 := witt_coordinate_span_1 p K (m + 1) k (fun i : ν => witt_vector_mv_polynomial_eval p K x (ρ i)) *
    witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with h_le_6002
  let W' : Submodule K (Pol_101 S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, exists_ring_maps_with_nilpotent_images p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
      add_mem' := fun ha hb J h1 h2 => by
        rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by
        rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have h_loc_13721 : ∀ P ∈ truncation_ideal p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [coefficient_eq_zero_of_index_le hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, h_arg_6791, -⟩ := special_linear p K (m + 1) η S w
  have h_loc_15441 : witt_evaluation_submodule p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤
          witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => h_arg_6791 _ _ a b ha hb
  have bounded_field_representation_one : witt_coordinate_span_1 p K (m + 1) k (fun i : ν => witt_vector_mv_polynomial_eval p K x (ρ i)) ≤
      witt_coordinate_span_1 p K (m + 1) k (fun i : ν => witt_vector_mv_polynomial_eval p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have h_loc_5629 : ∀ M ∈ weighted_polynomial_submodule_1 p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ weight_filtration_1 p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ weight_filtration_1 p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, eval_witt_substitution]
    set A := ev K _ (fun i => WittVector.map C (witt_vector_mv_polynomial_eval p K x (ρ i)) +
      exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := uniform_number_field_tuple_estimate hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => witt_vector_mv_polynomial_eval p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => witt_vector_mv_polynomial_eval p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (h_loc_13721 _ (Ideal.mul_mem_right _ _ hH))
    intro J blo_104 hJt
    have h1 := coeff_mul_mem_weight_filtration (m := m) A (V * ev K _ z B) J
      (witt_coordinate_span_1 p K (m + 1) k (fun i : ν => witt_vector_mv_polynomial_eval p K x (ρ i)))
      (witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => h_loc_16911 p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => matrix_diff_mono hI' _) _) hJt))
      (fun I' hI' => h_loc_15441 (coeff_mul_mem_weight_filtration (m := m) V (ev K _ z B) I' _ _
        (fun I'' h_ne_zero_1233 => hV I'' ((index_mono_1 h_ne_zero_1233).trans ((index_mono_1 hI').trans blo_104)))
        (fun I'' h_ne_zero_1233 => h_loc_22298 special_linear hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((index_mono_1 h_ne_zero_1233).trans ((index_mono_1 hI').trans blo_104)))))
    exact h1
  have szp_100 : ∀ P ∈ wronskian_bounds_of_group_data p K (m + 1) (t : ℝ) k
      (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * weight_filtration_1 p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact h_loc_5629 M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have h_loc_16021 : ev K _ z ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (complement_jacobian ρ)).coeff 0) =
      (witt_vector_mv_polynomial_eval p K z (complement_jacobian ρ)).coeff 0 := eval_witt_polynomial_coeff z _ (Nat.zero_le _)
  have hfin : V * U * witt_polynomial_atlas p m x g Q ∈ W' := by
    have := szp_100 _ hmem
    rwa [map_mul, map_pow, h_loc_16021, ← hU, ← hN, ← mul_assoc] at this
  have h_mem_588 : (V * U - 1) * witt_polynomial_atlas p m x g Q ∈ W' :=
    h_loc_13721 _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin h_mem_588
  rw [show V * U * witt_polynomial_atlas p m x g Q - (V * U - 1) * witt_polynomial_atlas p m x g Q =
    witt_polynomial_atlas p m x g Q by ring] at this
  exact this I hI hlo_166

end w_arith.FixedDegree_1

end
