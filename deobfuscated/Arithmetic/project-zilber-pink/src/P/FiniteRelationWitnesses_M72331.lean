import P.WeightedIrreducibilityBounds_M56581
import P.ExistsIntermediateFieldWithIndepGenera_M95694
import P.LeExpandedBoundOfLevelLe_M09462
import P.LocalComponentLifting_M45324
import P.HomogeneousIffEvalSmul_M68850
import P.ExistsPolynomialOfUnitDerivative_M11057

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.C.J
open Matrix finite_scale_index finite_scale_index.valuation_matrix_subring
structure FiniteRelationWitnesses (U : Type) (n N : ℕ) where
  mem_succ_of_bounded_iteration : Fin n → U → U → Prop
  z : Fin n → U
  β : Fin N → U
  coefficient_array : Fin n → Fin N → U
  h : ∀ l r, mem_succ_of_bounded_iteration l (β r) (coefficient_array l r)
abbrev NumberFieldGenerationBounds (n : ℕ) := Bool ⊕ Fin n
abbrev is_admissible_complex_matrix (U : Type) (n : ℕ) := (Option (Fin n) × U × U) ⊕ (Fin n × Fin n)
section
variable {U A A' : Type} [Fintype U] [CommRing A] [CommRing A'] {n N : ℕ} (I : FiniteRelationWitnesses U n N)
def matrix_representation_condition (w : NumberFieldGenerationBounds n → Matrix U (Fin N) A) (κ : Option (Fin n) → Matrix U U A) (T : Matrix (Fin n) (Fin n) A)
    (Γ : Fin n → Matrix (Fin N) (Fin N) A) (e : Matrix (Fin N) (Fin N) A) : Prop :=
  (∀ i u u', I.mem_succ_of_bounded_iteration i u u' → (w (.inl false) * Γ i + w (.inr i)) u = w (.inl false) u') ∧
  w (.inl true) * e = κ none * w (.inl false) ∧
  (κ none * w (.inl false)).submatrix I.z id = T * (w (.inl false)).submatrix I.z id ∧
  ∀ i, (κ (some i) * w (.inl false) + κ none * (w (.inl false) * Γ i + w (.inr i))).submatrix I.β id =
    ∑ l, T l i • (κ none * w (.inl false)).submatrix (I.coefficient_array l) id
def MonicPlaneModel (w : NumberFieldGenerationBounds n → Matrix U (Fin N) A) (k : is_admissible_complex_matrix U n → A) := matrix_representation_condition I w (fun o => of fun u v => k (.inl (o, u, v))) (of fun b i => k (.inr (b, i)))
def continuous_matrix_intertwining (π : A →+* A) (d : Fin n → Derivation ℤ A A) : NumberFieldGenerationBounds n → A → A
  | .inl false => id
  | .inl true => π
  | .inr i => d i
def admissible_of_bounded_matrix_tests (d : Fin n → Derivation ℤ A A) (κ : U → U → A) (t : Fin n → A) : is_admissible_complex_matrix U n → A
  | .inl (none, u, v) => κ u v
  | .inl (some i, u, v) => d i (κ u v)
  | .inr (b, i) => d i (t b)
variable {I} {w : NumberFieldGenerationBounds n → Matrix U (Fin N) A} {k : is_admissible_complex_matrix U n → A} {Γ : Fin n → transform_compatible N A} {e : transform_compatible N A} (φ : A →+* A')
theorem MonicPlaneModel.map (h : MonicPlaneModel I w k Γ e) : MonicPlaneModel I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ) := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => ?_, Matrix.ext fun p k => ?_, Matrix.ext fun p k => ?_, fun i => Matrix.ext fun p k => ?_⟩
  on_goal 1 => have := congrArg φ (congrFun (a i u u' n) k)
  on_goal 2 => have := congrArg φ (congrFun₂ b p k)
  on_goal 3 => have := congrArg φ (congrFun₂ c p k)
  on_goal 4 => have := congrArg φ (congrFun₂ (d i) p k)
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem MonicPlaneModel.matrix_bound_of_split_map (f : Function.Injective φ) (h : MonicPlaneModel I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ)) :
    MonicPlaneModel I w k Γ e := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => f ?_, Matrix.ext fun p k => f ?_, Matrix.ext fun p k => f ?_,
    fun i => Matrix.ext fun p k => f ?_⟩
  on_goal 1 => have := congrFun (a i u u' n) k
  on_goal 2 => have := congrFun₂ b p k
  on_goal 3 => have := congrFun₂ c p k
  on_goal 4 => have := congrFun₂ (d i) p k
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem MonicPlaneModel.recursive_weight_bound (h : MonicPlaneModel I w k Γ e) (i : Fin n) : (w (.inl false)).submatrix I.β id * Γ i =
    (w (.inl false)).submatrix (I.coefficient_array i) id - (w (.inr i)).submatrix I.β id :=
  eq_sub_of_add_eq (funext fun r => h.1 i _ _ (I.h i r))
omit [Fintype U] in
theorem solve {B X : transform_compatible N A} {Y : transform_compatible N A'} (u : IsUnit B.det) (h : B.map φ * Y = X.map φ) : Y = (B⁻¹ * X).map φ := by
  rw [Matrix.map_mul, ← h, ← Matrix.mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ φ.map_zero φ.map_one,
    Matrix.one_mul]
theorem exists_prime_le_of_derivative_det_not_mem (f : Function.Injective φ) (u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det)
    (h : ∃ Γ e, MonicPlaneModel I (fun o => (w o).map φ) (φ ∘ k) Γ e) : ∃ Γ e, MonicPlaneModel I w k Γ e := by
  obtain ⟨Γ, e, h⟩ := h
  have a := funext fun i => solve φ (u false) (Y := Γ i) (X := (w (.inl false)).submatrix (I.coefficient_array i) id - (w (.inr i)).submatrix I.β id)
    ((h.recursive_weight_bound i).trans (Matrix.map_sub _ φ.map_sub _ _).symm)
  have b := solve φ (u true) (Y := e) (X := ((of fun u v => k (.inl (none, u, v))) * w (.inl false)).submatrix I.β id)
    ((congrArg (·.submatrix I.β id) h.2.1).trans (congrArg (submatrix · I.β id)
      (Matrix.map_mul (f := φ) (L := of fun u v => k (.inl (none, u, v))) (M := w (.inl false))).symm))
  rw [a, b] at h
  exact ⟨_, _, h.matrix_bound_of_split_map φ f⟩

theorem mollify_support_and_fderiv {α β γ : Type} [Fintype β] (d : Derivation ℤ A A) (M : Matrix α β A) (M' : Matrix β γ A) :
    (M * M').map d = M.map d * M' + M * M'.map d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {π : A →+* A} {d : Fin n → Derivation ℤ A A} {κ : Matrix U U A} {t : Fin n → A} {j : Matrix U (Fin N) A}
theorem compatibility_of_iteration {m : ℕ} {ρ : Matrix U (Fin m) A} {V : Matrix (Fin N) (Fin m) A} {W : Matrix (Fin m) (Fin N) A} {g : transform_compatible m A}
    (transform_germ_unique : j * V = ρ) (valuation_le_pow_of_mem_pow : V * W = 1) (a : ∀ i u u', I.mem_succ_of_bounded_iteration i u u' → ρ.map (d i) u = ρ u') (b : ρ.map π * g = κ * ρ)
    (c : ∀ b, (κ * ρ) (I.z b) = ∑ i, d i (t b) • ρ (I.z i))
    (e : ∀ i r, (κ * ρ).map (d i) (I.β r) = ∑ l, d i (t l) • (κ * ρ) (I.coefficient_array l r)) :
    ∃ Γ e, MonicPlaneModel I (fun o => j.map (continuous_matrix_intertwining π d o)) (admissible_of_bounded_matrix_tests d κ t) Γ e := by
  have tez_100 : ρ * W = j := by rw [← transform_germ_unique, Matrix.mul_assoc, valuation_le_pow_of_mem_pow, Matrix.mul_one]
  have twm_100 : ∀ i, j * (V.map (d i) * W) + j.map (d i) = ρ.map (d i) * W := fun i => by
    rw [← transform_germ_unique, mollify_support_and_fderiv, Matrix.add_mul, Matrix.mul_assoc, valuation_le_pow_of_mem_pow, Matrix.mul_one, Matrix.mul_assoc, add_comm]
  have analytic_tensor_entry : κ * j = κ * ρ * W := by rw [Matrix.mul_assoc, tez_100]
  refine ⟨fun i => V.map (d i) * W, V.map π * g * W, fun i u u' h => ?_, ?_, ?_, fun i => ?_⟩
  · exact (congrFun (twm_100 i) u).trans ((congrArg (· ᵥ* W) (a i u u' h)).trans (congrFun tez_100 u'))
  · change j.map π * _ = κ * j
    rw [analytic_tensor_entry, ← b, ← transform_germ_unique, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  · change (κ * j).submatrix I.z id = (of fun b i => d i (t b)) * j.submatrix I.z id
    rw [analytic_tensor_entry, ← tez_100]
    funext p
    refine (congrArg (· ᵥ* W) (c p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply (M := of fun b i => d i (t b))]
    rfl
  · change (κ.map (d i) * j + κ * (j * (V.map (d i) * W) + j.map (d i))).submatrix I.β id =
      ∑ l, d i (t l) • (κ * j).submatrix (I.coefficient_array l) id
    rw [twm_100, analytic_tensor_entry, ← tez_100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, ← mollify_support_and_fderiv]
    funext p
    refine (congrArg (· ᵥ* W) (e i p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply]
    rfl
theorem flat (h : MonicPlaneModel I (fun o => j.map (continuous_matrix_intertwining π d o)) (admissible_of_bounded_matrix_tests d κ t) Γ e) {Z : transform_compatible N A} (z : Z * j.submatrix I.β id = 1)
    (ch : ∀ i a, d i (π a) = ∑ l, d i (t l) * π (d l a)) (i : Fin n) :
    e.map (d i) + e * Γ i = (∑ l, d i (t l) • (Γ l).map π) * e := by
  have b : ∀ f : Fin N → U, (j.submatrix f id).map π * e = (κ * j).submatrix f id := fun f => congrArg (·.submatrix f id) h.2.1
  have g : ∀ l, j.submatrix I.β id * Γ l = j.submatrix (I.coefficient_array l) id - (j.submatrix I.β id).map (d l) := h.recursive_weight_bound
  have c : ((κ * j).submatrix I.β id).map (d i) + (κ * j).submatrix I.β id * Γ i = ∑ l, d i (t l) • (κ * j).submatrix (I.coefficient_array l) id := by
    refine Eq.trans ?_ (h.2.2.2 i)
    change ((κ * j).map (d i) + κ * j * Γ i).submatrix I.β id = (κ.map (d i) * j + κ * (j * Γ i + j.map (d i))).submatrix I.β id
    rw [mollify_support_and_fderiv, Matrix.mul_add, Matrix.mul_assoc, add_assoc, add_comm (κ * j.map _)]
  have f : ((j.submatrix I.β id).map π).map (d i) = ∑ l, d i (t l) • ((j.submatrix I.β id).map (d l)).map π :=
    Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact ch i _
  have z' : Z.map π * (j.submatrix I.β id).map π = 1 := by rw [← Matrix.map_mul, z, Matrix.map_one _ π.map_zero π.map_one]
  simp only [← b] at c
  generalize j.submatrix I.β id = B at *
  refine (IsUnit.of_mul_eq_one_right _ z').mul_left_cancel ?_
  rw [mollify_support_and_fderiv, f, add_assoc, ← eq_sub_iff_add_eq', mul_assoc, ← mul_add] at c
  rw [c]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← Matrix.map_mul, g,
    Matrix.map_sub _ π.map_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

section
variable {P : BoundedMatrixComparison A N n} (ok : P.AffineRelationSystem)
include ok
theorem affine_row_derivative (i : Fin n) (r : complex_coordinate_condition N A) : (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) =
    (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i + (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := by
  funext j
  have a : (of fun j => r ᵥ* P.c j).map (P.d i) j = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) :=
    congrFun (mollify_support_and_fderiv (P.d i) (of fun _ : Unit => r) (P.c j)) ()
  have b : ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j = r ᵥ* matrix_relation_combine P.c ((P.Γ i)ᵀ j) := by
    rw [matrix_relation_combine, vecMul_sum]
    funext k
    simp only [vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, of_apply]
  change (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j = (of fun j => r ᵥ* P.c j).map (P.d i) j + (r ᵥ* P.c j) ᵥ* P.Γ i +
    ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, sub_eq_iff_eq_add.1 (ok.aev_100 i j), vecMul_add, vecMul_add]
  abel
theorem exists_conjugate_stabilizer [NoZeroDivisors A] [CharZero A] : ∃ X : Matrix (Fin N) (Fin n) A, P.l * X = 1 := by
  have a : matrix_relation_combine P.c P.h *ᵥ P.h = 0 := funext fun k => by
    refine add_self_eq_zero.1 ?_
    simp only [matrix_relation_combine, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring
  have b : P.l *ᵥ P.h = 0 := neg_eq_zero.1 (by rw [← neg_mulVec, ← ok.transfer_invariant_valuation_predicate.2, ← mulVec_mulVec, a, mulVec_zero])
  refine ⟨(of fun i => P.d i ∘ P.h - P.Γ i *ᵥ P.h)ᵀ, Matrix.ext fun p i => ?_⟩
  have c : P.d i (P.l p ⬝ᵥ P.h) = (P.d i ∘ P.l p) ⬝ᵥ P.h + P.l p ⬝ᵥ (P.d i ∘ P.h) :=
    congrFun₂ (mollify_support_and_fderiv (P.d i) P.l (of fun k (_ : Unit) => P.h k)) p ()
  have e : (P.d i ∘ P.l p + P.l p ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.translated_coordinate_estimate i p
  rw [show P.l p ⬝ᵥ P.h = 0 from congrFun b p, map_zero] at c
  rw [add_dotProduct, ← dotProduct_mulVec] at e
  change P.l p ⬝ᵥ (P.d i ∘ P.h - P.Γ i *ᵥ P.h) = _
  rw [dotProduct_sub, Matrix.one_apply]
  simp only [eq_comm (a := p)]
  split_ifs at e ⊢ <;> linear_combination -c - e
end
end

open K (ScaleDominates BoundedProjectionData PadicComplexValuation MapComplexityBound HasBoundedRelationComplexity Mie_100 section_coordinate_condition coordinate_row_pairing product_coordinate_model_of_automorphic_norm Sc quotient_mem_of_not_exceptional o097893)
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is Alg_100)
open M (smul_mixed_monomial_inl integer_exponent_data GeneralPosition_1 GermExpressionBound lowering_eq_inv_smul_raising)
structure IrreducibleChartCriterion (F : ℕ → ℕ) : Prop where
  g : GradedFractionGenerators F
  finite_closure_of_mul_sub_mul : K.number_field_valuation_condition_21
  wi : K.power_series_valuation_extension_principle
  tendsto_inv_pow_at_top_zero : K.local_valuation_condition_9
  r1 : M.parametrization_local_valuation_hypothesis F
  pow_100 : bounded_degree_rational_representation F
  tendsto_coeff_sum_smul : bounded_automorphy_valuation_locus F
section
variable {F : ℕ → ℕ} {R R' : ℕ} {α β γ σ : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] [WeightedAutomorphyFactor ℂ γ] [Fintype σ] {a : α} {x : β}
theorem arithmetic_projector_data_mono (h : ArithmeticProjectorData ℂ R a x) (l : R ≤ R') : ArithmeticProjectorData ℂ R' a x := fun j => (h j).imp fun _ k => ⟨AckermannBounds_1.closed_projective_embedding_mono k.1 l, k.2⟩
theorem arithmetic_projector_data_pi {y : σ → β} : ArithmeticProjectorData ℂ R a y ↔ ∀ i, ArithmeticProjectorData ℂ R a (y i) := ⟨fun h i j => h (i, j), fun h j => h j.1 j.2⟩
theorem arithmetic_projector_prod {y : γ} (h : ArithmeticProjectorData ℂ R a x) (h' : ArithmeticProjectorData ℂ R a y) : ArithmeticProjectorData ℂ R a (x, y) := Sum.rec h h'
theorem arithmetic_projector_data_prod {c : γ} (h : ArithmeticProjectorData ℂ R x c) : ArithmeticProjectorData ℂ R (a, x) c := fun j => by
  obtain ⟨P, p, e, t, n⟩ := h j
  have v : ∀ t : ℂ, ev (K := ℂ) ((a, x), t) (MvPolynomial.rename (Sum.map Sum.inr id) P) = ev (x, t) P := fun t =>
    (MvPolynomial.eval_rename _ _ _).trans (congrArg (MvPolynomial.eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  exact ⟨_, AckermannBounds_1.zero_free_polydisc_rename (Sum.inr_injective.sumMap Function.injective_id) p, (v _).trans e, t, (v t).trans_ne n⟩
variable (H : IrreducibleChartCriterion F) (b : ContainsSpecialLinear_1 R) {f : β → γ} (i : ℕ) (hf : Mie_100 period_point_functional (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination i)) f 30)
theorem estimate_of_bounded_index (j : ℕ) (l : j ≤ 36 := by omega) : A j ((product_coordinate_model_of_automorphic_norm H.g b).arithmetic_function_family_of_intertwining i) ≤ (product_coordinate_model_of_automorphic_norm H.g b).arithmetic_function_family_of_intertwining (i + 4) :=
  (K.generated_subring_le H.g (n := 4) l _).trans_eq ((Function.iterate_add_apply F 4 i R).symm.trans (congrArg (F^[·] R) (add_comm 4 i)))
include hf
theorem polynomial_growth_bound_2 (x : β) : ArithmeticProjectorData ℂ (A 32 ((product_coordinate_model_of_automorphic_norm H.g b).arithmetic_function_family_of_intertwining i)) x (f x) :=
  ((H.wi β γ _ ((coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination i)).definable_vector_combination 30) (ScaleDominates.matrix_evaluations_eq_on_domain hf.g.c).le (ScaleDominates.r hf.g.c).le _ hf.g.h () x _ rfl).2
    (Set.countable_singleton (f x))).1
theorem is_algebraic_of_mem_adjoin_1 (c : smooth_transition_chain_rule ℂ α ≤ R) (h : ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm H.g b).arithmetic_function_family_of_intertwining i) a x) : ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm H.g b).arithmetic_function_family_of_intertwining (i + 5)) a (f x) := fun j =>
  arithmetic_projector_data_mono (H.r1 α β _ ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination (i + 4)) (c.trans ((product_coordinate_model_of_automorphic_norm H.g b).up (i := 0))) ((ScaleDominates.matrix_evaluations_eq_on_domain hf.g.c).le.trans (estimate_of_bounded_index H b i 30)) a x _
    (arithmetic_projector_data_mono h (product_coordinate_model_of_automorphic_norm H.g b).up) (arithmetic_projector_data_prod fun _ => arithmetic_projector_data_mono (polynomial_growth_bound_2 H b i hf x) (estimate_of_bounded_index H b i 32) j)) ((product_coordinate_model_of_automorphic_norm H.g b).resolution_step_of_smooth _).ge ()
theorem transport_matrix_bound (h : dependent_automorphy_entries ℂ ((product_coordinate_model_of_automorphic_norm H.g b).arithmetic_function_family_of_intertwining i) x) : dependent_automorphy_entries ℂ ((product_coordinate_model_of_automorphic_norm H.g b).arithmetic_function_family_of_intertwining (i + 4)) (f x) := fun j =>
  AckermannBounds_1.is_dependent_over_set_mono_1 (H.tendsto_inv_pow_at_top_zero.1 β γ _ ((coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination i)).definable_vector_combination 32) ((ScaleDominates.matrix_evaluations_eq_on_domain hf.g.c).le.trans (AckermannBounds_1.valuation_bound_mono_3 (by omega) _))
    ((ScaleDominates.r hf.g.c).le.trans (AckermannBounds_1.valuation_bound_mono_3 (by omega) _)) x _ (fun j => AckermannBounds_1.is_dependent_over_set_mono_1 (h j) (AckermannBounds_1.le_expanded_bound_of_level_le 32 _)) (polynomial_growth_bound_2 H b i hf x) j)
    (estimate_of_bounded_index H b i 33)
end

section
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {n R R' : ℕ} (a : ConvexCoordinateChart m n) {x ξ : T.X} {B : Subgroup T.G} {ι : Type}
theorem integer_exponent_data_mono (h : integer_exponent_data m R) (l : R ≤ R') : integer_exponent_data m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.expression_bound_condition_mono h.2.2.2.2.2 l⟩
theorem exists_bounded_degree_representation {f : T.R} (h : GermExpressionBound m R f) : ∃ p : (m.κ → ℂ) → ℂ, GeneratedDegreeBound ℂ R p ∧ ∀ x, T.ev x f = p (smul_mixed_monomial_inl m x) := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨fun y => MvPolynomial.aeval y P, fun _ => ⟨MvPolynomial.rename (·, ()) (MvPolynomial.map (algebraMap Alg_100 ℂ) P),
    AckermannBounds_1.zero_free_polydisc_rename (Prod.mk_left_injective ()) ⟨le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) p.1, fun μ => ?_⟩,
    fun y => ((MvPolynomial.eval_rename (·, ()) (fun j => y j.1) _).trans (MvPolynomial.eval_map (algebraMap Alg_100 ℂ) y P)).symm⟩, fun x => eval_aeval_coordinates_1 m x P⟩
  rw [MvPolynomial.coeff_map]
  exact K.P.dependent_map _ (p.2 μ)
theorem ideal_tuple_mul_coordinate : T.ideal_tuple_condition (T.k * (T.n + 1) + 2) (m.z (a.I 0) * m.J a.I) := by
  rw [mul_comm (m.z _)]
  exact ideal_tuple_condition_mul_3 (j := 1) (IntegralValuations.P.transpose_mul_symplectic_form a.I) (m.map_zeta_ratio_inv_action _)
theorem generated_algebra_of_general_position (h : GeneralPosition_1 ξ) (hx : a.GeneratedFunctionAlgebra x) (g : T.G) : a.GeneratedFunctionAlgebra (g • ξ) := fun e => hx (by
  rw [← inv_inv g, ← eval_action_1, map_eq_zero_iff _ h, map_eq_zero_iff _ (T.ρ _).injective] at e
  rw [e, map_zero])
theorem eval_weighted_constraint (q : Alg_100) : Val B x (algebraic_numbers_map T q) q := ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, one_mem_fixed, ideal_tuple_algebraic_constant q, ideal_tuple_one_1,
  by simp, by rw [map_one, mul_one, map_algebraic_numbers], by rw [map_one, mul_one]; exact ((T.ev x).commutes q).symm⟩
theorem place_val_linear_combination (s : Finset ι) {f : ι → T.F} {v : ι → ℂ} (h : ∀ i, Val B x (f i) (v i)) : Val B x (∑ i ∈ s, f i) (∑ i ∈ s, v i) :=
  Finset.sum_hom_rel (r := Val B x) val_zero_1 fun i _ _ => val_add_1 (h i)
theorem intertwining_map_sum [Fintype ι] {g : T.G} {π : T.F →+* T.F} (p : Int_100 g π) (o : NumberFieldGenerationBounds n) (c : ι → Alg_100) (f : ι → T.F) :
    continuous_matrix_intertwining π a.d o (∑ i, algebraic_numbers_map T (c i) * f i) = ∑ i, algebraic_numbers_map T (c i) * continuous_matrix_intertwining π a.d o (f i) := by
  have e : ∀ q, π (algebraic_numbers_map T q) = algebraic_numbers_map T q := fun q => T.φ.injective (by
    rw [p, map_algebraic_numbers, P.ext_apply_inclusion]; exact congrArg _ ((T.ρ _).commutes q))
  rcases o with (_ | _) | i
  exacts [rfl, by simp only [continuous_matrix_intertwining, map_sum, map_mul, e], by
    simp only [continuous_matrix_intertwining, map_sum, Derivation.leibniz, derivation_algebraic_eq_zero, mul_zero, add_zero, smul_eq_mul]]
abbrev Mat_100 (κ : Type) [Fintype κ] (R d : ℕ) := {p : Fin (R + 1) × (κ → Fin (R * d + 1)) // ∑ i, (p.2 i).1 = d * p.1.1}
def aeval_preserves_congruence {κ : Type} [Fintype κ] (R d : ℕ) (i : κ) (p : (κ → ℂ) → ℂ) (y : κ → ℂ) (μ : Mat_100 κ R d) : ℂ :=
  (∏ j, y j ^ (μ.1.2 j).1) / (y i * p y) ^ μ.1.1.1
open Classical in
theorem val_of_generated_function_algebra (hx : a.GeneratedFunctionAlgebra x) (R : ℕ) {p : (m.κ → ℂ) → ℂ} (hp : ∀ x, T.ev x (m.J a.I) = p (smul_mixed_monomial_inl m x)) :
    ∃ φ : Mat_100 m.κ R (T.k * (T.n + 1) + 2) → T.F, (∀ x, a.GeneratedFunctionAlgebra x → ∀ μ, Val m.Γ x (φ μ) (aeval_preserves_congruence R _ (a.I 0) p (smul_mixed_monomial_inl m x) μ)) ∧
      ∀ f, LocalAutomorphismCompatibility R m a (fun _ => True) f → ∃ c : _ → Alg_100, f = ∑ μ, algebraic_numbers_map T (c μ) * φ μ := by
  have dg : ∀ μ : Mat_100 m.κ R (T.k * (T.n + 1) + 2), T.ideal_tuple_condition ((T.k * (T.n + 1) + 2) * μ.1.1.1) (∏ j, m.z j ^ (μ.1.2 j).1) := fun μ s x => by
    simp only [← μ.2, map_prod, map_pow, homogeneous_iff_eval_smul.1 (m.map_zeta_ratio_inv_action _) s x, mul_pow, pow_one, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  choose φ hφ using fun μ => (T.mem_range_iff_exists_quotient _).2 ⟨_, _, _, dg μ, homogeneous_pow (ideal_tuple_mul_coordinate a) μ.1.1.1, rfl⟩
  have wei_121 : ∀ e, T.ι ((m.z (a.I 0) * m.J a.I) ^ e) ≠ 0 := fun e => by rw [map_pow]; exact pow_ne_zero _ (inclusion_ne_zero_of_eval_ne_zero_2 hx)
  refine ⟨φ, fun x h μ => ?_, ?_⟩
  · have e : T.ev x ((m.z (a.I 0) * m.J a.I) ^ μ.1.1.1) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h
    refine ⟨_, _, Finset.prod_induction _ (· ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) (fun _ _ => fixed_mul_mem) one_mem_fixed fun j _ => fixed_subring_pow_mem (P.mem_subgroup_space_of_mem_top j) _, _,
      fixed_subring_pow_mem (fixed_mul_mem (P.mem_subgroup_space_of_mem_top _) (m.lift_period_matrix _)) _, dg μ, homogeneous_pow (ideal_tuple_mul_coordinate a) _, e, by rw [hφ, div_mul_cancel₀ _ (wei_121 _)],
      (eq_div_iff e).1 ?_⟩
    simp only [aeval_preserves_congruence, map_prod, map_pow, map_mul, hp, smul_mixed_monomial_inl]
  rintro f ⟨e, le, Φ, fx, -, d, q⟩
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : MvPolynomial m.κ Alg_100, Q.IsHomogeneous (e * (T.k * (T.n + 1) + 2)) ∧ MvPolynomial.aeval m.z Q = Φ := by
    obtain ⟨Q, rfl⟩ : ∃ Q, MvPolynomial.aeval m.z Q = Φ := (Algebra.adjoin_range_eq_range_aeval Alg_100 m.z).le ((m.full _).1 fx)
    have := homogeneous_components_unique d (fun i => homogeneous_aeval_mem_grade m (Q.homogeneousComponent_isHomogeneous i))
      ((congrArg _ Q.sum_homogeneousComponent.symm).trans (map_sum _ _ _))
    by_cases h : e * (T.k * (T.n + 1) + 2) ∈ Finset.range (Q.totalDegree + 1)
    exacts [⟨_, Q.homogeneousComponent_isHomogeneous _, (this.1 _ h).trans (if_pos rfl)⟩,
      ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, (map_zero _).trans (this.2 h).symm⟩]
  have : Nonempty (Mat_100 m.κ R (T.k * (T.n + 1) + 2)) := ⟨⟨0, by simp⟩⟩
  choose! μ h1 h2 using fun ν (h : ν ∈ Q.support) => show ∃ μ : Mat_100 m.κ R (T.k * (T.n + 1) + 2), μ.1.1.1 = e ∧ ∀ j, (μ.1.2 j).1 = ν j from
    have s : ∑ j, ν j = e * (T.k * (T.n + 1) + 2) := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hQ (MvPolynomial.mem_support_iff.1 h)
    ⟨⟨(⟨e, Nat.lt_succ_of_le le⟩, fun j => ⟨ν j, Nat.lt_succ_of_le (((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq s).trans (Nat.mul_le_mul_right _ le))⟩), s.trans (mul_comm _ _)⟩, rfl, fun _ => rfl⟩
  refine ⟨fun μ' => ∑ ν ∈ Q.support with μ ν = μ', Q.coeff ν, Eq.trans (T.φ.injective ?_)
    ((Finset.sum_fiberwise Q.support μ fun ν => algebraic_numbers_map T (Q.coeff ν) * φ (μ ν)).symm.trans (Finset.sum_congr rfl fun μ' _ => ?_))⟩
  · rw [← map_pow, ← eq_div_iff (wei_121 e)] at q
    rw [q, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ν h => ?_
    rw [map_mul, map_mul, map_algebraic_numbers, hφ, h1 ν h, mul_div_assoc, Finset.prod_congr rfl fun j _ => congrArg (m.z j ^ ·) (h2 ν h j)]
  · rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν h => by rw [(Finset.mem_filter.1 h).2]
end

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : Sc) [K.ProductCoordinateModel period_point_functional s] {κ U V M : Type} [Fintype κ] [Fintype U] [Fintype V] [Fintype M] {n N R d : ℕ}
  [ScaleDominates s (Fintype.card κ) 0] [ScaleDominates s (Fintype.card U) 0] [ScaleDominates s (Fintype.card V) 0] [ScaleDominates s (Fintype.card M) 0] [ScaleDominates s n 0] [ScaleDominates s N 0]
theorem section_coordinate_bound {α β : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] {f : α → β} {j : ℕ} [h : section_coordinate_condition period_point_functional s (fun p : α × Unit => f p.1) j] (l : j ≤ 26 := by decide) :
    Mie_100 period_point_functional s f 30 :=
  have := ScaleDominates.r h.p.g.c
  have := ScaleDominates.matrix_evaluations_eq_on_domain (ScaleDominates.matrix_evaluations_eq_on_domain h.p.g.c).le
  have i : PadicComplexValuation ℂ s (fun p : α × β => p) (max j j + 1) := .id'
  have q : MapComplexityBound ℂ s (fun p : α × β => ((p.1, ()), p.2)) (max j j + 1) :=
    ⟨i.c, Sum.rec (Sum.rec (fun y => i.h (.inl y)) (·.elim)) fun y => i.h (.inr y)⟩
  ⟨(h.p.g.comp _ _ _ (h' := q)).up⟩
open Classical in
theorem is_form_comp_of_conjugate_mem [ScaleDominates s R 0] [ScaleDominates s d 0] (i : κ) {p : (κ → ℂ) → ℂ} (h : GeneratedDegreeBound ℂ R p) : Mie_100 period_point_functional s (aeval_preserves_congruence R d i p) 30 := by
  have := (PadicComplexValuation.reindex_bounded_family (s := s) h).comp
  unfold aeval_preserves_congruence
  exact section_coordinate_bound s
theorem lie_word_functional_dot (c : U → V → M → ℂ) [BoundedProjectionData ℂ s c 0] : Mie_100 period_point_functional s (fun v : M → ℂ => of fun u k => c u k ⬝ᵥ v) 30 := section_coordinate_bound s
theorem bounded_complexity_of_bounded_automorphy {C : Matrix U V ℂ → Prop} {Q : (NumberFieldGenerationBounds n → Matrix U V ℂ) × (κ → ℂ) → Prop} {S : ((NumberFieldGenerationBounds n × M) ⊕ κ → ℂ) → Prop}
    (c : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 0) C) (q : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 0) Q) (h : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 0) S) : HasBoundedRelationComplexity period_point_functional s (fun _ (p : (M → ℂ) × (U → V → M → ℂ)) =>
      C (of fun u k => p.2 u k ⬝ᵥ p.1) ∧ ∀ v, S v → Q (fun o => of fun u k => p.2 u k ⬝ᵥ fun μ => v (.inl (o, μ)), v ∘ .inr)) 30 := by
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) c).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) q).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) h).comp
  exact HasBoundedRelationComplexity.up inferInstance (by decide)
variable (I : FiniteRelationWitnesses U n N)
def has_scaled_derivative_denominators (v : Matrix U (Fin N) ℂ) : Prop := ¬(v.submatrix I.β id).det = 0 ∧ ∃ X : Matrix (Fin N) (Fin n) ℂ, v.submatrix I.z id * X = 1
def Qq (p : (NumberFieldGenerationBounds n → Matrix U (Fin N) ℂ) × (is_admissible_complex_matrix U n → ℂ)) : Prop :=
  (∀ b, ¬((p.1 (.inl b)).submatrix I.β id).det = 0) → ∃ Γ e, MonicPlaneModel I p.1 p.2 Γ e
theorem bounded_scaled_derivative_denominators : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 30) (has_scaled_derivative_denominators I) := by
  unfold has_scaled_derivative_denominators
  exact K.unary_relation_complexity_bound s 30
theorem bounded_automorphy_of_chart : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 36) (Qq I) := by
  have : HasBoundedRelationComplexity period_point_functional s (fun _ (p : (NumberFieldGenerationBounds n → Matrix U (Fin N) ℂ) × (Option (Fin n) → Matrix U U ℂ) × Matrix (Fin n) (Fin n) ℂ) =>
      ∃ Γ e, matrix_representation_condition I p.1 p.2.1 p.2.2 Γ e) 30 := by
    unfold matrix_representation_condition
    exact HasBoundedRelationComplexity.up inferInstance (by decide)
  have : HasBoundedRelationComplexity period_point_functional s (fun _ (p : (NumberFieldGenerationBounds n → Matrix U (Fin N) ℂ) × (is_admissible_complex_matrix U n → ℂ)) => ∃ Γ e, MonicPlaneModel I p.1 p.2 Γ e) 32 :=
    (this.comp _ (fun p : (NumberFieldGenerationBounds n → Matrix U (Fin N) ℂ) × (is_admissible_complex_matrix U n → ℂ) =>
      (p.1, fun o => of fun u v => p.2 (.inl (o, u, v)), of fun b i => p.2 (.inr (b, i)))) _).up (by decide)
  unfold Qq
  exact quotient_mem_of_not_exceptional s 36
theorem bounded_minor_inverse_transform : Mie_100 period_point_functional s (fun v : Matrix U (Fin N) ℂ => v * (v.submatrix I.β id)⁻¹) 30 := section_coordinate_bound s
theorem lie_word_alternating_sum (p q : Fin n → U) : Mie_100 period_point_functional s (fun v : Matrix U (Fin N) ℂ =>
    of fun j k => ∑ i, (v (p i) k * v (q i) j - v (p i) j * v (q i) k)) 30 := section_coordinate_bound s
theorem lie_word_symmetric_product : Mie_100 period_point_functional s (fun p : transform_compatible N ℂ × transform_compatible N ℂ × transform_compatible N ℂ => p.1 + p.2.1 * p.2.2 + p.2.2ᵀ * p.2.1) 30 := section_coordinate_bound s
theorem lie_word_inverse_trace_matrix : Mie_100 period_point_functional s (fun c : Fin N → transform_compatible N ℂ => (of fun i j => (c i * c j).trace)⁻¹) 30 := section_coordinate_bound s
theorem lie_word_matrix_product (u v : U) (i : κ) [ScaleDominates s R 0] [ScaleDominates s d 0] {q : (κ → ℂ) → ℂ} (h : GeneratedDegreeBound ℂ R q) :
    Mie_100 period_point_functional s (fun p : (Matrix U U ℂ × Matrix U (Fin N) ℂ × transform_compatible N ℂ) × (κ → ℂ) =>
      (p.1.1 * p.1.2.1 * p.1.2.2 * (p.1.1 * p.1.2.1)ᵀ) u v * (p.2 i * q p.2) ^ d) 30 := by
  have := (PadicComplexValuation.reindex_bounded_family (s := s) h).comp
  exact section_coordinate_bound s
theorem bounded_coordinate_ratio_transform (p : Fin n → κ) (i : κ) : Mie_100 period_point_functional s (fun y : κ → ℂ => fun b => y (p b) / y i) 30 := section_coordinate_bound s
end

section
variable {F : ℕ → ℕ} (H : IrreducibleChartCriterion F) {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {n N R : ℕ} (a : ConvexCoordinateChart m n) {x ξ : T.X} {ε : T.F →+* ℂ} {g : T.G} {π : T.F →+* T.F}
  {U V κ : Type} [Fintype U] [Fintype V] [Fintype κ]
theorem function_space_dimension_le (h : Fintype.card κ ≤ R) : smooth_transition_chain_rule ℂ (κ → ℂ) ≤ R := ((Fintype.card_prod κ Unit).trans (mul_one _)).trans_le h
theorem degree_sum_le_cubic_bound (b : ContainsSpecialLinear_1 R) {k : ℕ} (h : k ≤ R) (i : ℕ) : ScaleDominates (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination i)) k 0 := ⟨h.trans ((product_coordinate_model_of_automorphic_norm H.g b).up (Nat.zero_le i))⟩
theorem pow_le_pow_of_exponent_bound (b : ContainsSpecialLinear_1 R) (k i : ℕ) {j : ℕ} [ScaleDominates (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination 0)) k j] (l : j ≤ 9 := by decide) :
    ScaleDominates (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination (i + 1))) k 0 := ⟨((o097893 (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination 0)) k 9 l).trans (H.g.le R)).trans ((product_coordinate_model_of_automorphic_norm H.g b).up (Nat.le_add_left 1 i))⟩
theorem eigenvalue_valuation_eq_of_integral_left_mul {B : Subgroup T.G} (c : κ → Alg_100) {f : κ → T.F} {v : κ → ℂ} (h : ∀ i, Val B x (f i) (v i)) :
    Val B x (∑ i, algebraic_numbers_map T (c i) * f i) ((fun i => (c i : ℂ)) ⬝ᵥ v) := place_val_linear_combination _ fun i => val_mul_1 (eval_weighted_constraint _) (h i)
include H in
open Classical in
theorem spec (h0 : integer_exponent_data m R) (gp : BoundedCentralizerWitness ξ ε) (hx : a.GeneratedFunctionAlgebra x) (pb : Int_100 g π) (complex_coordinate_components : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c)
    {p : (m.κ → ℂ) → ℂ} (hp : GeneratedDegreeBound ℂ R p) (h_loc_17516 : ∀ x, T.ev x (m.J a.I) = p (smul_mixed_monomial_inl m x)) (variable_degree_and_coeff_le : dependent_automorphy_entries ℂ R (smul_mixed_monomial_inl m x))
    (r1 : ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (smul_mixed_monomial_inl m ξ)) (weierstrass_invariants_and_torsion_mem : ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (smul_mixed_monomial_inl m (g • ξ))) (h_loc_11205 : Fintype.card U ≤ R) (is_adic_complete_span_singleton : Fintype.card V ≤ R)
    (h_loc_9676 : Fintype.card κ ≤ R) {j₀ : Matrix U V T.F} (exists_invariant_of_bounded_degree : ∀ u v, LocalAutomorphismCompatibility R m a (fun _ => True) (j₀ u v)) {k : κ → T.F}
    (rk : ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (ε ∘ k)) {C : Matrix U V ℂ → Prop} {Q : (NumberFieldGenerationBounds n → Matrix U V ℂ) × (κ → ℂ) → Prop} (bounded_relation_complexity_of_projection : bounded_automorphy_condition R C) (theta_relation_value : bounded_automorphy_condition R Q)
    (hC : ∀ v : Matrix U V ℂ, (∀ u i, Val ⊥ x (j₀ u i) (v u i)) → C v)
    (hQ : ∀ x (w : NumberFieldGenerationBounds n → Matrix U V ℂ) k', (∀ o u i, Val ⊥ x (continuous_matrix_intertwining π a.d o (j₀ u i)) (w o u i)) → (∀ i, Val ⊥ x (k i) (k' i)) → Q (w, k')) :
    ∃ j : Matrix U V T.F, (∃ v : Matrix U V ℂ, (∀ u i, Val m.Γ x (j u i) (v u i)) ∧ C v) ∧
      Q (fun o => (j.map (continuous_matrix_intertwining π a.d o)).map ε, ε ∘ k) ∧ ArithmeticProjectorData ℂ (F^[17] R) (smul_mixed_monomial_inl m ξ) (j.map ε) := by
  have b := h0.1
  have u0 := fun i => (product_coordinate_model_of_automorphic_norm H.g b).up (Nat.zero_le i)
  have := fun i => H.finite_closure_of_mul_sub_mul.coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination i)
  have := degree_sum_le_cubic_bound H b h0.2.1
  have := degree_sum_le_cubic_bound H b h0.2.2.2.1
  have := degree_sum_le_cubic_bound H b h0.2.2.2.2.1
  have := degree_sum_le_cubic_bound H b (a.hn.trans_le h0.2.2.2.1)
  have := degree_sum_le_cubic_bound H b le_rfl
  have := degree_sum_le_cubic_bound H b h_loc_11205
  have := degree_sum_le_cubic_bound H b is_adic_complete_span_singleton
  have := degree_sum_le_cubic_bound H b h_loc_9676
  have valuation_prime_pow_mul_le := fun i => pow_le_pow_of_exponent_bound H b (Fintype.card (Mat_100 m.κ R (T.k * (T.n + 1) + 2))) i
  have exists_valuation_comparison_family := have := pow_le_pow_of_exponent_bound H b (T.k * (T.n + 1) + 2) 0; is_form_comp_of_conjugate_mem (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination (0 + 1))) (d := T.k * (T.n + 1) + 2) (a.I 0) hp
  obtain ⟨φ, v1, v2⟩ := val_of_generated_function_algebra a hx R h_loc_17516
  choose c hc using fun u i => v2 _ (exists_invariant_of_bounded_degree u i)
  have h_loc_21622 : a.GeneratedFunctionAlgebra ξ := one_smul T.G ξ ▸ generated_algebra_of_general_position a gp.1 hx 1
  have bracket_quadratic_form_le := is_algebraic_of_mem_adjoin_1 H b 1 exists_valuation_comparison_family (function_space_dimension_le h0.2.1) (arithmetic_projector_data_mono r1 (u0 _))
  have definable_formula_exists_arrays := is_algebraic_of_mem_adjoin_1 H b 1 exists_valuation_comparison_family (function_space_dimension_le h0.2.1) (arithmetic_projector_data_mono weierstrass_invariants_and_torsion_mem (u0 _))
  have affine_relation_system_and := transport_matrix_bound H b 1 exists_valuation_comparison_family fun j => AckermannBounds_1.is_dependent_over_set_mono_1 (variable_degree_and_coeff_le j) (u0 _)
  rw [← funext fun μ => val_unique_2 (gp.2 _) (P.val_bot_of_val (v1 ξ h_loc_21622 μ))] at bracket_quadratic_form_le
  rw [← funext fun μ => val_unique_2 (gp.2 _) ((complex_coordinate_components _ _ _).2 (P.val_bot_of_val (v1 _ (generated_algebra_of_general_position a gp.1 hx g) μ)))] at definable_formula_exists_arrays
  generalize aeval_preserves_congruence R (T.k * (T.n + 1) + 2) (a.I 0) p = mv at *
  obtain ⟨S, weighted_characteristic_integral, h_arg_1582, sum_mul_map_sub_sum⟩ := H.tendsto_coeff_sum_smul T m _ (integer_exponent_data_mono h0 (u0 7)) ξ ε gp _ (Sum.elim (fun o : NumberFieldGenerationBounds n × _ => continuous_matrix_intertwining π a.d o.1 (φ o.2)) k)
    (((o097893 (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination (0 + 1))) _ 9).trans (estimate_of_bounded_index H b 1 9)).trans (product_coordinate_model_of_automorphic_norm H.g b).up) (arithmetic_projector_data_pi.2 (by
      rintro (⟨(_ | _) | i, μ⟩ | i)
      exacts [arithmetic_projector_data_mono (arithmetic_projector_data_pi.1 bracket_quadratic_form_le μ) (product_coordinate_model_of_automorphic_norm H.g b).up, arithmetic_projector_data_mono (arithmetic_projector_data_pi.1 definable_formula_exists_arrays μ) (product_coordinate_model_of_automorphic_norm H.g b).up, arithmetic_projector_data_mono (H.pow_100 T m _ (integer_exponent_data_mono h0 (u0 _)) ξ ε gp n a i _ h_loc_21622
        (arithmetic_projector_data_pi.1 bracket_quadratic_form_le μ)) ((product_coordinate_model_of_automorphic_norm H.g b).resolution_step_of_smooth 6).ge, arithmetic_projector_data_mono (arithmetic_projector_data_pi.1 rk i) (u0 _)]))
  have D := bounded_complexity_of_bounded_automorphy (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination (7 + 1))) (K.P.expression_bound_condition_mono bounded_relation_complexity_of_projection (u0 _)) (K.P.expression_bound_condition_mono theta_relation_value (u0 _)) (K.P.expression_bound_condition_mono weighted_characteristic_integral ((product_coordinate_model_of_automorphic_norm H.g b).resolution_step_of_smooth 7).ge)
  obtain ⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, ry⟩ := (H.wi _ _ _ ((coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination 8)).definable_vector_combination 30) (ScaleDominates.matrix_evaluations_eq_on_domain D.c).le (ScaleDominates.r D.c).le _ D.h () (mv (smul_mixed_monomial_inl m x))
    (fun u i μ => (c u i μ : ℂ)) ⟨hC _ fun u i => hc u i ▸ eigenvalue_valuation_eq_of_integral_left_mul _ fun μ => P.val_bot_of_val (v1 x hx μ), fun v wed_100 => by
      obtain ⟨x', h⟩ := sum_mul_map_sub_sum v wed_100
      refine hQ x' _ _ (fun o u i => ?_) fun i => h (.inr i)
      rw [hc, intertwining_map_sum a pb]
      exact eigenvalue_valuation_eq_of_integral_left_mul _ fun μ => h (.inl (o, μ))⟩).1
  have ay : dependent_automorphy_entries ℂ ((product_coordinate_model_of_automorphic_norm H.g b).arithmetic_function_family_of_intertwining (8 + 4)) y := fun j => AckermannBounds_1.is_dependent_over_set_mono_1 (H.tendsto_inv_pow_at_top_zero.1 _ _ _ ((coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination 8)).definable_vector_combination 32)
    ((ScaleDominates.matrix_evaluations_eq_on_domain D.c).le.trans (AckermannBounds_1.valuation_bound_mono_3 (by omega) _)) ((ScaleDominates.r D.c).le.trans (AckermannBounds_1.valuation_bound_mono_3 (by omega) _)) _ y
    (fun j => AckermannBounds_1.is_dependent_over_set_mono_1 (affine_relation_system_and j) (((product_coordinate_model_of_automorphic_norm H.g b).up (j := 8)).trans (AckermannBounds_1.le_expanded_bound_of_level_le 32 _))) ry j) (estimate_of_bounded_index H b 8 33)
  obtain ⟨c', rfl⟩ : ∃ c' : U → V → _ → Alg_100, y = fun u i μ => (c' u i μ : ℂ) := ⟨fun u i μ => ⟨y u i μ, mem_algebraicClosure_iff.2
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((ay (u, i, μ, ())).imp fun _ h => ⟨h.1, h.2.2.2⟩))⟩, rfl⟩
  have e : ∀ o, ((of fun u i => ∑ μ, algebraic_numbers_map T (c' u i μ) * φ μ).map (continuous_matrix_intertwining π a.d o)).map ε =
      of fun u i => (fun μ => (c' u i μ : ℂ)) ⬝ᵥ fun μ => ε (continuous_matrix_intertwining π a.d o (φ μ)) := fun o => Matrix.ext fun u i =>
    (congrArg ε (intertwining_map_sum a pb o _ _)).trans (val_unique_2 (gp.2 _) (eigenvalue_valuation_eq_of_integral_left_mul _ fun _ => gp.2 _))
  refine ⟨_, ⟨_, fun u i => eigenvalue_valuation_eq_of_integral_left_mul _ (v1 x hx), mixed_anticommutator_eq_scaled_delta⟩, funext e ▸ y2 _ h_arg_1582, ?_⟩
  have : BoundedProjectionData ℂ (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g b).definable_vector_combination (11 + 1))) (fun u i μ => (c' u i μ : ℂ)) 0 := ⟨ay⟩
  have := is_algebraic_of_mem_adjoin_1 H b (11 + 1) (lie_word_functional_dot _ fun u i μ => (c' u i μ : ℂ)) (function_space_dimension_le h0.2.1) (arithmetic_projector_data_mono bracket_quadratic_form_le ((product_coordinate_model_of_automorphic_norm H.g b).up (i := 1 + 5)))
  exact (congrArg _ (e (.inl false))).mpr this

theorem bounded_generated_family_transfer {I : FiniteRelationWitnesses U n N} {A : Type} [Field A] (i : T.F →+* A) {w : NumberFieldGenerationBounds n → Matrix U (Fin N) T.F} {k : is_admissible_complex_matrix U n → T.F}
    {w' : NumberFieldGenerationBounds n → Matrix U (Fin N) ℂ} {k' : is_admissible_complex_matrix U n → ℂ} (hw : ∀ o u i, Val ⊥ x (w o u i) (w' o u i)) (hk : ∀ i, Val ⊥ x (k i) (k' i))
    (d : ∀ b, ¬((w' (.inl b)).submatrix I.β id).det = 0)
    (h : (∀ b, ¬(((w (.inl b)).map i).submatrix I.β id).det = 0) → ∃ Γ e, MonicPlaneModel I (fun o => (w o).map i) (i ∘ k) Γ e) :
    (∃ Γ e, MonicPlaneModel I w' k' Γ e) ∧ ∃ (Γ : Fin n → transform_compatible N (orbit_subring T ⊥ x)) (e Z : transform_compatible N (orbit_subring T ⊥ x)),
      MonicPlaneModel I w k (fun i => (Γ i).map (↑)) (e.map (↑)) ∧ Z.map (↑) * (w (.inl false)).submatrix I.β id = 1 := by
  obtain ⟨w, rfl⟩ : ∃ w₀ : NumberFieldGenerationBounds n → Matrix U (Fin N) (orbit_subring T ⊥ x), w = fun o => (w₀ o).map (orbit_subring T ⊥ x).subtype :=
    ⟨fun o u i => ⟨_, _, hw o u i⟩, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k₀ : is_admissible_complex_matrix U n → orbit_subring T ⊥ x, k = (orbit_subring T ⊥ x).subtype ∘ k₀ := ⟨fun i => ⟨_, _, hk i⟩, rfl⟩
  obtain rfl : w' = fun o => (w o).map (orbit_evaluation T ⊥ x) := funext fun o => Matrix.ext fun u i => val_unique_2 (hw o u i) (orbit_element_has_value _)
  obtain rfl : k' = orbit_evaluation T ⊥ x ∘ k := funext fun i => val_unique_2 (hk i) (orbit_element_has_value _)
  have u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det := fun b =>
    have z := ((orbit_evaluation T ⊥ x).map_det ((w (.inl b)).submatrix I.β id)).trans_ne (d b)
    .of_mul_eq_one ⟨_, _, val_inv_3 (orbit_element_has_value _) z⟩ (Subtype.ext (mul_inv_cancel₀ fun e => z (by
      rw [show ((w (.inl b)).submatrix I.β id).det = 0 from Subtype.ext e, map_zero])))
  obtain ⟨Γ, e, E⟩ := exists_prime_le_of_derivative_det_not_mem (i.comp (orbit_subring T ⊥ x).subtype) (i.injective.comp Subtype.val_injective) u (h fun b =>
    ((i.comp (orbit_subring T ⊥ x).subtype).map_det ((w (.inl b)).submatrix I.β id)).symm.trans_ne ((u b).map _).ne_zero)
  exact ⟨⟨_, _, E.map _⟩, Γ, e, _, E.map (orbit_subring T ⊥ x).subtype, (Matrix.map_mul (f := (orbit_subring T ⊥ x).subtype)).symm.trans
    ((congrArg (·.map (orbit_subring T ⊥ x).subtype) (nonsing_inv_mul _ (u false))).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
theorem mixed_monomial_successor_ratio (h : a.GeneratedFunctionAlgebra x) (b : Fin n) : Val m.Γ x (a.t b) (smul_mixed_monomial_inl m x (a.I (b.cast a.hn).succ) / smul_mixed_monomial_inl m x (a.I 0)) :=
  have z := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨1, _, P.mem_subgroup_space_of_mem_top _, _, P.mem_subgroup_space_of_mem_top _, m.map_zeta_ratio_inv_action _, m.map_zeta_ratio_inv_action _, z, by rw [(a.ht b).1, div_mul_cancel₀ _ (inclusion_ne_zero_of_eval_ne_zero_2 z)], div_mul_cancel₀ _ z⟩
theorem exists_bounded_centralizer_of_general_position (h : GeneralPosition_1 ξ) : ∃ ε, BoundedCentralizerWitness ξ ε := by
  have l : ∀ f, f ∈ orbit_subring T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨f, rfl⟩
    obtain rfl | z := eq_or_ne q 0
    · rw [map_zero, div_zero, map_eq_zero] at e
      exact e ▸ zero_mem _
    have y := (map_ne_zero_iff _ h).2 z
    exact ⟨_, j, p, mem_bottom_filtration _, q, mem_bottom_filtration _, dp, dq, y, by rw [e, div_mul_cancel₀ _ (inclusion_ne_zero_of_eval_ne_zero_2 y)], div_mul_cancel₀ _ y⟩
  exact ⟨(orbit_evaluation T ⊥ ξ).comp ((RingHom.id _).codRestrict _ l), h, fun f => orbit_element_has_value ⟨f, l f⟩⟩
theorem zero_free_polydisc_monomial_1 {A : Type} [CommRing A] (b : 1 ≤ R) (ν : κ →₀ ℕ) (z : ℤ) (l : ν.sum (fun _ => id) ≤ 1) (h : |z| ≤ 1) :
    ZeroFreePolydisc R (MvPolynomial.monomial ν (z : A)) := by
  classical
  have c : ∀ z : ℤ, |z| ≤ 1 → is_dependent_over_set R (z : A) := fun z h => ⟨_, Polynomial.X_sub_C_ne_zero z,
    (Polynomial.natDegree_X_sub_C_le _).trans b, fun i => le_trans (by
      rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, h, -eq_intCast]) (Nat.one_le_cast.2 b), by simp⟩
  refine ⟨((MvPolynomial.totalDegree_monomial_le _ _).trans l).trans b, fun ν' => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [c z h, Int.cast_zero (R := A) ▸ c 0 (by simp)]
theorem coordinate_degree_bound_3 (b : 1 ≤ R) (i : m.κ) : lowering_eq_inv_smul_raising m R (m.z i) := by
  refine ⟨_, Polynomial.monic_X_sub_C (m.z i), (Polynomial.natDegree_X_sub_C_le _).trans b, fun k => ?_, by simp⟩
  rcases k with _ | _ | k
  · refine ⟨_, zero_free_polydisc_monomial_1 b (.single i 1) (-1) (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, map_intCast]
    simp
  · refine ⟨_, zero_free_polydisc_monomial_1 b 0 1 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp
  · refine ⟨_, zero_free_polydisc_monomial_1 b 0 0 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp [Polynomial.coeff_X]
theorem exists_lattice_encoding_of_length_le_three : ∀ w : List (Fin n), w.length ≤ 3 → ∀ b, ∃ u : BoundedLatticePairs n, det_scaled_evaluations_eq_smul u = w ∧ u.2 = b
  | [], _, b => ⟨(![none, none, none], b), by simp [det_scaled_evaluations_eq_smul], rfl⟩
  | [i], _, b => ⟨(![some i, none, none], b), by simp [det_scaled_evaluations_eq_smul], rfl⟩
  | [i, j], _, b => ⟨(![some i, some j, none], b), by simp [det_scaled_evaluations_eq_smul], rfl⟩
  | [i, j, k], _, b => ⟨(![some i, some j, some k], b), by simp [det_scaled_evaluations_eq_smul], rfl⟩
  | _ :: _ :: _ :: _ :: _, h, _ => by simp only [List.length_cons] at h; omega
theorem linear_coeff_vector_none (b : Fin n) : det_scaled_evaluations_eq_smul (fun _ => none, b) = [] := by simp [det_scaled_evaluations_eq_smul]
theorem exists_nonsingular_derivative_matrix {A : Type} [CommRing A] (Q : BoundedMatrixComparison A N n) {j : Matrix (BoundedLatticePairs n) (Fin N) A} (z : ∀ b, Q.l b = j (fun _ => none, b))
    (h : ∀ i u u', det_scaled_evaluations_eq_smul u' = i :: det_scaled_evaluations_eq_smul u ∧ u'.2 = u.2 → (j * Q.Γ i + j.map (Q.d i)) u = j u') (u : BoundedLatticePairs n) : Q.exists_glued_residue_data (det_scaled_evaluations_eq_smul u) u.2 = j u := by
  induction e : det_scaled_evaluations_eq_smul u generalizing u with
  | nil =>
    refine (z _).trans (congrArg j (Prod.ext (funext fun i => ?_) rfl))
    cases q : u.1 i with
    | none => rfl
    | some k => exact absurd (e ▸ show k ∈ det_scaled_evaluations_eq_smul u from List.mem_filterMap.2 ⟨some k, List.mem_ofFn.2 ⟨i, q⟩, rfl⟩) List.not_mem_nil
  | cons i w ih =>
    have l : (det_scaled_evaluations_eq_smul u).length ≤ 3 := (List.length_filterMap_le _ _).trans_eq List.length_ofFn
    obtain ⟨u', rfl, p⟩ := exists_lattice_encoding_of_length_le_three w (by rw [e, List.length_cons] at l; omega) u.2
    rw [← h i u' u ⟨e, p.symm⟩, ← p]
    exact (congrArg (fun r => Q.d i ∘ r + r ᵥ* Q.Γ i) (ih u' rfl)).trans (add_comm _ _)
theorem exists_galois_level_witness {A : Type} [CommRing A] (σ : A →+* A) {Z B Γ : transform_compatible N A} (z : Z * B = 1) (b : B.map σ = B) (h : (B * Γ).map σ = B * Γ) :
    Γ.map σ = Γ := by
  rw [Matrix.map_mul, b] at h
  exact (IsUnit.of_mul_eq_one_right _ z).mul_left_cancel h
end
end PolynomialMethods.C.J
