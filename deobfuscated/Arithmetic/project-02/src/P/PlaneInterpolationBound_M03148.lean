import P.FgAdjoinAndIsTranscendenceBasis_M69025

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {g k d : ℕ}

def plane_coordinate_condition (C : FixedPairDecomposition ℂ g) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : GaloisEquivariantPlaneData k d) : Prop :=
  ∀ φ f : C.ring, φ.1 = shift C k a → f.1 = shift C (k + 1) a' → QuadraticAlgebraPresentation φ f u

theorem shift_zero_eq_value {R : Type} [CommRing R] (C : FixedPairDecomposition R g) (k : ℕ) : shift C k 0 = C.f k := by
  simp [shift]

theorem separable_iff_discr_ne_zero (b : Fin d → ℂ) : (monic_of_monic_specializations b).Separable ↔ (monic_of_monic_specializations b).discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : monic_of_monic_specializations b = C 1 := by simp [monic_of_monic_specializations]
    rw [h, discr_C]
    simp [separable_one]
  · have hm := specialization_monic b
    have hpos : 0 < (monic_of_monic_specializations b).degree := natDegree_pos_iff_degree_pos.1 (by rw [nat_degree_monic_specialization]; exact hd)
    rw [separable_def, ← isUnit_resultant_iff_isCoprime hm, isUnit_iff_ne_zero, natDegree_derivative,
      resultant_deriv hpos, hm.leadingCoeff]
    simp

theorem Bou_101.exists_subset_shift_of_norm_le (cl : Bou_101) {R : Type} [CommRing R] {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hk : 2 * g ≤ k)
    (a : Fin k → R) : ∃ φ : C.ring, φ.1 = shift C k a ∧ laurent_series_condition k φ.1 := by
  obtain ⟨h₁, h₂⟩ := ((cl g R C hC).2.2.2.1 k hk (shift C k a)).2 ⟨a, rfl⟩
  exact ⟨⟨_, h₁⟩, rfl, h₂⟩

theorem differential_extension_condition_3.polynomial_subalgebra_restriction (pf : differential_extension_condition_3) {P : Type} {O : Set P} (hO : O.Nonempty) (S : Subalgebra ℂ (P → ℂ))
    (hS : ∀ F ∈ S, ∀ F', EqOn F F' O → F' ∈ S) {G : Finset ℕ} {C : P → FixedPairDecomposition ℂ g} {a : P → Fin k → ℂ}
    {a' : P → Fin (k + 1) → ℂ} (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (hC : ∀ p ∈ O, (C p).theta_value_entry_nonvanishing ∧ (C p).card_mul_error_le = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S)
    (ha : ∀ j, (fun p => a p j) ∈ S) (ha' : ∀ j, (fun p => a' p j) ∈ S) :
    ∃ u : P → GaloisEquivariantPlaneData k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
      (fun p => (monic_of_monic_specializations (u p).2).discr) ∈ S ∧ ∀ p ∈ O, plane_coordinate_condition (C p) (a p) (a' p) (u p) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hO
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf g k d P S G (fun p => if p ∈ O then C p else C p₀) a a' hk hg hd
    (fun p => by
      by_cases hp : p ∈ O
      · simpa [hp] using hC p hp
      · simpa [hp] using hC p₀ hp₀)
    (fun j w => hS _ (hc j w) _ fun p hp => by simp [hp]) ha ha'
  refine ⟨u, h₁, h₂, h₃, fun p hp => ?_⟩
  have h : plane_coordinate_condition (if p ∈ O then C p else C p₀) (a p) (a' p) (u p) := fun φ f hφ hf => (h₄ p φ f hφ hf _).2 rfl
  simpa only [hp, ↓reduceIte] using h

theorem plane_coordinate_condition.plane_interpolation_bound (cl : Bou_101) (pf : differential_extension_condition_3) {C : FixedPairDecomposition ℂ g} (hC : C.theta_value_entry_nonvanishing) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : GaloisEquivariantPlaneData k d}
    (hu : plane_coordinate_condition C a a' u) (wed_100 : plane_coordinate_condition C a a' v) : u = v := by
  obtain ⟨φ, hφ, -⟩ := cl.exists_subset_shift_of_norm_le hC hg a
  obtain ⟨f, hf, -⟩ := cl.exists_subset_shift_of_norm_le hC (hg.trans k.le_succ) a'
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.card_mul_error_le (fun _ => C) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [(hw () φ f hφ hf u).1 (hu φ f hφ hf), (hw () φ f hφ hf v).1 (wed_100 φ f hφ hf)]

def polynomial_function_hom (k : ℕ) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] (Fin k → ℂ) → ℂ :=
  AlgHom.pi fun a => MvPolynomial.aeval a

theorem plane_coordinate_condition.plane_coordinate_interpolation (cl : Bou_101) (pf : differential_extension_condition_3) {C : FixedPairDecomposition ℂ g} (hC : C.theta_value_entry_nonvanishing) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' a'' : Fin (k + 1) → ℂ} {u v : GaloisEquivariantPlaneData k d}
    (hu : plane_coordinate_condition C a a' u) (wed_100 : plane_coordinate_condition C a a'' v) : u.2 = v.2 := by
  obtain ⟨f, hf, -⟩ := cl.exists_subset_shift_of_norm_le hC (hg.trans k.le_succ) a'
  have h : plane_coordinate_condition C a a'' (v.1, u.2) := fun φ f' hφ hf' =>
    have h := wed_100 φ f' hφ hf'
    ⟨h.1, h.2.1, h.2.2.1, (hu φ f hφ hf).2.2.2⟩
  exact (Prod.ext_iff.1 (h.plane_interpolation_bound cl pf hC hk hg hd wed_100)).2

theorem exists_plane_coordinates (cl : Bou_101) (pf : differential_extension_condition_3) {C : FixedPairDecomposition ℂ g} (hC : C.theta_value_entry_nonvanishing) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) : ∃ Q : MvPolynomial (Fin k) ℂ, ∀ (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
      (u : GaloisEquivariantPlaneData k d), plane_coordinate_condition C a a' u → ((monic_of_monic_specializations u.2).Separable ↔ MvPolynomial.eval a Q ≠ 0) := by
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ (polynomial_function_hom k).range := fun c =>
    (polynomial_function_hom k).range.algebraMap_mem c
  have hX : ∀ j, (fun p : Fin k → ℂ => p j) ∈ (polynomial_function_hom k).range := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, funext fun p => MvPolynomial.aeval_X p j⟩
  obtain ⟨w, -, -, hQ, hw⟩ := pf.polynomial_subalgebra_restriction (O := univ) ⟨0, trivial⟩ (polynomial_function_hom k).range
    (fun F hF F' h => (eqOn_univ _ _).1 h ▸ hF) (G := C.card_mul_error_le)
    (C := fun _ => C) (a := fun p => p) (a' := fun _ => 0) hk hg hd (fun _ _ => ⟨hC, rfl⟩)
    (fun j w => hconst (C.c j w)) hX fun _ => hconst 0
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hQ
  refine ⟨Q, fun a a' u hu => ?_⟩
  have h : MvPolynomial.aeval a Q = (monic_of_monic_specializations (w a).2).discr := congrFun hQ a
  rw [hu.plane_coordinate_interpolation cl pf hC hk hg hd (hw a trivial), separable_iff_discr_ne_zero, ← h, MvPolynomial.aeval_eq_eval]

theorem plane_coordinate_condition.related_images_iff_integral (cl : Bou_101) (admissible_polynomial_family_estimate : differential_field_hypothesis) (nm : laurent_algebra_prime_power_window_criterion) {C : FixedPairDecomposition ℂ g} (hC : C.theta_value_entry_nonvanishing)
    (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : GaloisEquivariantPlaneData k d} (hu : plane_coordinate_condition C a a' u) :
    u.RelatedMatrixImages ↔ IsIntegrallyClosed C.ring := by
  obtain ⟨φ, hφ, -⟩ := cl.exists_subset_shift_of_norm_le hC hg a
  obtain ⟨f, hf, -⟩ := cl.exists_subset_shift_of_norm_le hC (hg.trans k.le_succ) a'
  exact (nm C.ring g k d φ f u (admissible_polynomial_family_estimate.1 g C hC) hk (hu φ f hφ hf)).1

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
