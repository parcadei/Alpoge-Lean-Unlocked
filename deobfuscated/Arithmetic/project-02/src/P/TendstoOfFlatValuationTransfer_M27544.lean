import P.Bounded_M94421

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

namespace GeometricExtension

theorem normalized_polynomial_eq_iff {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : ultrafilter_map_condition 𝒰 ℓ) {w w' : ∀ k, L k} : ℓ w = ℓ w' ↔ ∀ᶠ k in 𝒰, w k = w' k := by
  rw [← sub_eq_zero, ← map_sub, h.2]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem local_factor_congruence {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : ultrafilter_map_condition 𝒰 ℓ) {n : ℕ} {A : ∀ k, Fin n → L k} (hA : ∀ k, A k ≠ 0) : (fun i => ℓ fun k => A k i) ≠ 0 := by
  intro e
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => (h.2 _).1 (congrFun e i)).exists
  exact hA k (funext hk)

variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem lift_unique_of_jacobian (h : has_rational_function_value q f a) (h' : has_rational_function_value q f b) : a = b := by
  obtain ⟨φ, f1, -⟩ := (bound_index.dedekind_integrality _ _ q).1
  exact ((f1 _ _).1 h).2.symm.trans ((f1 _ _).1 h').2

theorem ex (h : f ∈ localRing_1 (combine_projector_height_bounds q)) : ∃ a, has_rational_function_value q f a := by
  obtain ⟨φ, f1, -⟩ := (bound_index.dedekind_integrality _ _ q).1
  exact ⟨_, (f1 _ _).2 ⟨h, rfl⟩⟩

theorem pow_mul_mem_of_span_mul_le (h : has_rational_function_value q f a) : f ∈ localRing_1 (combine_projector_height_bounds q) := by
  obtain ⟨φ, f1, -⟩ := (bound_index.dedekind_integrality _ _ q).1
  exact ((f1 _ _).1 h).1

theorem lattice_condition_mul_vec_iff (h : has_rational_function_value q f a) : a ≠ 0 ↔ is_unit_at (combine_projector_height_bounds q) f := by
  obtain ⟨φ, f1, f2⟩ := (bound_index.dedekind_integrality _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  exact f2 _

theorem mul (h : has_rational_function_value q f a) (h' : has_rational_function_value q g b) : has_rational_function_value q (f * g) (a * b) := by
  obtain ⟨φ, f1, -⟩ := (bound_index.dedekind_integrality _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨mul_mem m m', map_mul φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem add (h : has_rational_function_value q f a) (h' : has_rational_function_value q g b) : has_rational_function_value q (f + g) (a + b) := by
  obtain ⟨φ, f1, -⟩ := (bound_index.dedekind_integrality _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨add_mem m m', map_add φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem tendsto_of_flat_valuation_transfer : has_rational_function_value q 1 1 := by
  obtain ⟨φ, f1, -⟩ := (bound_index.dedekind_integrality _ _ q).1
  exact (f1 _ _).2 ⟨one_mem _, map_one φ⟩

theorem pow (h : has_rational_function_value q f a) (n : ℕ) : has_rational_function_value q (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using tendsto_of_flat_valuation_transfer
  | succ n ih => simpa [pow_succ] using mul ih h

theorem exi_104 (h : has_rational_function_value q f a) (h0 : a ≠ 0) : has_rational_function_value q f⁻¹ a⁻¹ := by
  obtain ⟨pair_eq_code_of_equality, -, m⟩ := (lattice_condition_mul_vec_iff h).1 h0
  obtain ⟨b, hb⟩ := ex m
  have := mul h hb
  rw [mul_inv_cancel₀ pair_eq_code_of_equality] at this
  rwa [← eq_inv_of_mul_eq_one_right (lift_unique_of_jacobian this tendsto_of_flat_valuation_transfer)]

variable {y z : X}

theorem valuation_eq_one_of_mul_eq_one (h : is_unit_at y f) (h' : is_unit_at y g) : is_unit_at y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv f g ▸ mul_mem h.2.2 h'.2.2⟩

theorem matrix_local_condition_inv (h : is_unit_at y f) : is_unit_at y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, (inv_inv f).symm ▸ h.2.1⟩

theorem is_unit_at_generalization (s : z ⤳ y) (h : is_unit_at y f) : is_unit_at z f :=
  ⟨h.1, (bound_index.witt_integrality X).2.1 y z s h.2.1, (bound_index.witt_integrality X).2.1 y z s h.2.2⟩

end GeometricExtension

end w_arith.UniformTestBounds.separates_subsets
