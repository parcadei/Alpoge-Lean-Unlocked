import P.TranslatedFrame_M71539

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace finite_matrix_condition

variable {p : ℕ} [Fact p.Prime]

theorem det_teichmuller_update {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l
        (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem mul_diagonal_eq_scale_witt_column {A σ : Type} [Fintype A] [DecidableEq A] (l : A)
    (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ)
    (w : Matrix σ A (witt_vector_ring p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p))) =
        scale_witt_column l t w := by
  ext α k
  rw [Matrix.mul_diagonal, scale_witt_column, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem exists_coefficient_level_estimate {W : PrimeLocalAnalysis.prime_measure_space_2 p} (u : (Ari_102.Pri_101.Moc_101 W.M)ˣ) :
    ∃ (Φ : W.M.toint_102.Hom W.M.toint_102) (hΦ : Fin_101.is_measure_preserving Φ), ∀ x, induced_element_map hΦ x =
        Ari_102.Pri_101.unit_action_hom u • x := by
  obtain ⟨Φ, hΦ, app⟩ := Fin_101.exists_measure_preserving_transform u
  exact ⟨Φ, hΦ, fun x => Mri_100.ext (funext
      fun s => by rw [Ari_102.Pri_101.induced_element_step, Ari_102.Pri_101.scalar_action_transforms_filtration_steps, app])⟩

theorem eventually_div_pow_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop,
    c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end finite_matrix_condition

open finite_matrix_condition in
theorem finite_matrix_condition_holds_2 : finite_matrix_condition := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨det_teichmuller_update l t, fun Z I τ _ _ L a int_109 hL => ⟨Z, int_109, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, tendsto_abs_eval_sub⟩ := rule.witt_transform_of_linear_independent Z l int_109
  choose c hc using fun i => tendsto_abs_eval_sub (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and
      (eventually_all.2 fun i => eventually_div_pow_le (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, h_diff_47⟩ := exists_coefficient_level_estimate (N.tor p D (transform_padic_unit D t))
  obtain ⟨Ψ, hΨ, h_mem_1374⟩ := exists_coefficient_level_estimate (N.tor p D (transform_padic_unit D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [h_mem_1374, h_diff_47, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [h_diff_47, mul_diagonal_eq_scale_witt_column]
    exact (hD.1 i).mono (hD.2 i)

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)
open Ari_102.PrimeLocalAnalysis (siegel_uniformization_1 prime_condition_of_surjective)

namespace residue_independence_of_det_one_frames

def embedding_matrix {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem embedding_matrix_sum {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((embedding_matrix i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [embedding_matrix]

theorem mul_embedding_matrix_inl {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (embedding_matrix i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [embedding_matrix]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [embedding_matrix, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem lifted_basis_mul_embedding {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) :
        IntegralDifferentialBasis (M * (embedding_matrix i).map (Int.cast : ℤ → witt_vector_ring p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p) fun β =>
      Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (embedding_matrix i).map (Int.cast : ℤ → witt_vector_ring p)) γ l).coeff 0) = fun γ β =>
          (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, mul_embedding_matrix_inl]
  rw [h]
  exact hM

theorem lifted_basis_mul_unit_det {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (witt_vector_ring p)} {w : Matrix σ A (witt_vector_ring p)}
    (hL : IntegralDifferentialBasis L) (hw : IntegralDifferentialBasis w) : IntegralDifferentialBasis (L * w) := by
  let f : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l =>
      ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f,
        ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end residue_independence_of_det_one_frames

open residue_independence_of_det_one_frames in
theorem finite_matrix_bound_holds : residue_independence_of_det_one_frames := by
  intro trace_mul_nilpotent_eq_zero p _ _ W n ζ ξ κ _ _ _ rule mat_109 A σ I τ _ _ _ _ _ _ Z w L a int_109 hw hL
  classical
  obtain ⟨i, g, dif_105, hg⟩ := trace_mul_nilpotent_eq_zero p A σ w hw
  obtain ⟨V, h_loc_6571, -, -⟩ := rule.scaled_box_comparison (B := Unit) Z Z int_109 int_109
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (witt_vector_ring p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (witt_vector_ring p) := (embedding_matrix i).map (Int.cast : ℤ → witt_vector_ring p)
  let Q : Matrix A (A ⊕ Unit) (witt_vector_ring p) :=
      (embedding_matrix (Function.Embedding.refl A)).map (Int.cast : ℤ → witt_vector_ring p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, dif_105]
  have h_le_6047 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, mul_embedding_matrix_inl]
      simp [g', e, P, Matrix.mul_apply, embedding_matrix, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, embedding_matrix, (hg α).1]
  obtain ⟨-, h_cont_63⟩ := mat_109 g' hdet'
  obtain ⟨E, hE, h_loc_19040⟩ := h_cont_63 (Sum.elim Z V) (fun j => L j * P) a h_loc_6571 fun j =>
      lifted_basis_mul_embedding i (hL j)
  have hsub : siegel_uniformization_1 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (prime_condition_of_surjective (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := h_loc_19040 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hle_121 : (fun α ω => ∑ β, ((embedding_matrix i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact embedding_matrix_sum i (fun β => E β ω) α
  have h_loc_129 : (fun ω α => ∑ β, ((embedding_matrix i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α =>
      E (Sum.inl (i α)) ω := by
    funext ω α
    exact embedding_matrix_sum i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((embedding_matrix (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact embedding_matrix_sum (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h_loc_14667 : (fun ω l => ∑ β, ((embedding_matrix (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact embedding_matrix_sum (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (embedding_matrix i) (L j) (a j) hE (by rw [h_loc_129]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (embedding_matrix (Function.Embedding.refl A)) (L j * w) (a j) h_loc_6571
    (by rw [h_loc_14667]; exact int_109) (lifted_basis_mul_unit_det (hL j) hw)
  rw [hle_121] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← h_le_6047, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

def modular_matrix_condition_2 : Prop := prime_measure_square_corner_bounds → residue_ring_matrix_condition_1 → teichmuller_diagonal_identity_1 →
    independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ =>
  residue_independence_condition ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a
      (α γ : σ) (i : ℕ)
    (t : PrimeLocalAnalysis.padic_matrix_set_transform p), α ≠ γ → siegel_uniformization_1 (fun ω α => E α ω) →
        (∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) (m + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (witt_vector_ring p)).updateRow α
      (Pi.single α (1 : witt_vector_ring p) + ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p t) •
          (Pi.single γ (1 : witt_vector_ring p) : σ → witt_vector_ring p)))
      a = ζ E a

def residue_ring_matrix_bound : Prop := prime_measure_square_corner_bounds → local_residue_of_independence → residue_matrix_relation → residue_matrix_bound_2 → residue_ring_matrix_condition_1 → teichmuller_diagonal_identity_1 →
    modular_matrix_condition_2 →
  independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ => residue_independence_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (u : σ → witt_vector_ring p),
    siegel_uniformization_1 (fun ω α => E α ω) → (∀ α, (p : witt_vector_ring p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open w_arith.AllDegreesForm_1

theorem residue_matrix_of_modular_bounds (h_arg_1706 : local_residue_of_independence) (gram : residue_matrix_bound_2) (sub : residue_matrix_relation) (h_arg_9615 : residue_ring_matrix_condition_1)
    (witt_weight_bound_teichmuller : teichmuller_diagonal_identity_1) (h_arg_12650 : modular_matrix_condition_2) (one : residue_ring_matrix_bound) :
        residue_matrix_condition_5 :=
  fun lim => one lim h_arg_1706 sub gram h_arg_9615 witt_weight_bound_teichmuller h_arg_12650

theorem modular_compatibility_of_rank (h_arg_1706 : local_residue_of_independence) (gram : residue_matrix_bound_2) (sub : residue_matrix_relation) (normal : arithmetic_elimination_condition_1)
    (h_arg_9615 : residue_ring_matrix_condition_1)
    (witt_weight_bound_teichmuller : teichmuller_diagonal_identity_1) (h_arg_12650 : modular_matrix_condition_2) (one : residue_ring_matrix_bound)
    (unit : residue_matrix_condition_2)
    (h_arg_8899 : residue_matrix_condition_7) (finite_polynomial_system_estimate : row_add_invariance_criterion) : modular_compatibility :=
  modular_compatibility_of_matrix h_arg_1706 gram sub normal h_arg_9615 witt_weight_bound_teichmuller
    (residue_matrix_of_modular_bounds h_arg_1706 gram sub h_arg_9615 witt_weight_bound_teichmuller h_arg_12650 one) unit h_arg_8899 finite_polynomial_system_estimate

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

private theorem eq_of_square_corner_bounds (lim : prime_measure_square_corner_bounds) {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (PrimeLocalAnalysis.padic_matrix_set_transform p)}
    {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, SquareCornerBounds x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => SquareCornerBounds.exists_root_reflection_matrix x (by simp)⟩
      ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem torsion_action_estimate {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (PrimeLocalAnalysis.padic_matrix_set_transform p)} {x y : M.F} {c : ℝ}
    (t : ℝ≥0) (h : SquareCornerBounds x y c) : SquareCornerBounds (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.nnreal_zero_smul, MetricCone.nnreal_zero_smul]
    exact SquareCornerBounds.exists_root_reflection_matrix _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [Mri_100.smul_step_bounds ht, Mri_100.smul_step_bounds ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem lifted_field_basis_one {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IntegralDifferentialBasis (1 : Matrix σ σ (witt_vector_ring p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (witt_vector_ring p)) α l).coeff 0) = fun α =>
      Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold IntegralDifferentialBasis
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem residue_matrix_condition_holds_3 : local_residue_of_independence := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b int_109 hw => ?_, fun {A σ} _ _ _ Z w t a int_109 hw => ?_⟩
  · obtain ⟨E, hE, mab_100⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] int_109 hw
      fun _ => lifted_field_basis_one
    refine eq_of_square_corner_bounds lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := mab_100 ε hε
    have n0 := hN 0
    have n1 := hN 1
    have power_growth_estimate_of_le_pow := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 power_growth_estimate_of_le_pow
    rw [induced_element_map, Fin_101.map_binary_sum] at power_growth_estimate_of_le_pow
    have := power_growth_estimate_of_le_pow.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, mab_100⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] int_109 hw
      fun _ => lifted_field_basis_one
    refine eq_of_square_corner_bounds lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := mab_100 ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [induced_element_map, Fin_101.map_cone_smul] at n1
    have := n1.symm.trans (torsion_action_estimate t n0)
    exact this.mono (by nlinarith)

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end
