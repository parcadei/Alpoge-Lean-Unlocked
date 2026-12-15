import P.LocalCongruenceOfIntertwining_M77392
import P.StageBoundMono_M44305
import P.NormSqMulPowLeSumOfSquares_M28955

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
namespace ArithmeticAlgebra.ArithmeticCoordinates_1
open PolynomialMethods PolynomialMethods.K PolynomialMethods.AckermannBounds_1
open SiegelGeometry (HomogeneousEliminationData)
open is_admissible_matrix.C (polarization_symm)
variable {κ κ₂ ι : Type} {n n' m m' m₂ Z : ℕ}

theorem scale_add (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem exi_101 {π₁ : κ₂ → κ} {π₂ : κ₂ → ι} {a a' : κ → ℂ} {b b' : ι → ℂ} {u : ι} (exists_injective_matrix_extension : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
    (h : HomogeneousEliminationData (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : HomogeneousEliminationData a a' := by
  obtain ⟨s, -, e⟩ := polarization_symm h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := exists_injective_matrix_extension k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact polarization_symm ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem bounded_automorphy_mono_congr {α : Type} [WeightedAutomorphyFactor ℂ α] {S S' : α → Prop} (h : bounded_automorphy_condition Z S) (l : Z ≤ n) (e : ∀ w, S' w ↔ S w) : bounded_automorphy_condition n S' :=
  P.expression_bound_condition_mono (fun _ _ _ _ q k => (e _).2 (h _ _ _ _ q ((e _).1 k))) l
variable (z : ContainsSpecialLinear_1 Z)
include z
theorem dot_singleton_coordinate (l : n ≤ Z) {a b : Fin n → ℂ} (u : ∀ i, is_dependent_over_set Z (a i)) (v : ∀ i, is_dependent_over_set Z (b i)) : is_dependent_over_set (A 1 Z) (∑ i, a i * b i) :=
  have : ScaleDominates (det_102 z) n 0 := ⟨l⟩
  have : BoundedProjectionData ℂ (det_102 z) a 0 := ⟨fun i => u i.1⟩
  have : BoundedProjectionData ℂ (det_102 z) b 0 := ⟨fun i => v i.1⟩
  have := K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 z) 99 (b := ∑ i, a i * b i)
  is_dependent_over_set_mono_1 (this ()) (special_linear_bound_aux z 99)
theorem exists_local_modular_solution (l : n ≤ Z) {b : ι → Fin n → ℂ} {t : ι → ℂ} {s : Fin n → ℂ} (u : ∀ p i, is_dependent_over_set Z (b p i)) (v : ∀ p, is_dependent_over_set Z (t p))
    (h : ∀ x, (∀ p, ∑ i, x i * b p i = t p) ↔ x = s) (i) : is_dependent_over_set (A 4 Z) (s i) := by
  have : ScaleDominates (det_102 z) n 0 := ⟨l⟩
  have : ∀ p, BoundedProjectionData ℂ (det_102 z) (b p) 0 := fun p => ⟨fun i => u p i.1⟩
  have : ∀ p, BoundedProjectionData ℂ (det_102 z) (t p) 0 := fun p => ⟨fun _ => v p⟩
  have d : bounded_automorphy_condition (A 1 Z) fun x : Unit × (Fin n → ℂ) => ∀ p, ∑ i, x.2 i * b p i = t p := bounded_relation_estimate z
  have c : smooth_transition_chain_rule ℂ (Fin n → ℂ) ≤ A 1 Z := bound_of_contains_special_linear z _
  have r : ArithmeticProjectorData ℂ (A 2 (A 1 Z)) () s := ((box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit _ _ ((coordinate_row_pairing z).definable_vector_combination 1) (Nat.zero_le _) c _ d () () s ((h s).2 rfl)).2
    ((Set.countable_singleton s).mono fun x e => (h x).1 e)).1
  rw [scale_add] at r
  have q : dependent_automorphy_entries ℂ (A 1 (A 3 Z)) s := box_parametrization_principle.weighted_vanishing_transfer.1 Unit _ _ ((coordinate_row_pairing z).definable_vector_combination 3) (Nat.zero_le _) (c.trans (ArithmeticAlgebra.stage_bound_mono_1 (by omega) Z)) _ _ (·.elim) r
  rw [scale_add] at q
  exact q (i, ())
theorem bounded_automorphy_of_coordinate_pullback [Fintype κ] [Fintype κ₂] (π₁ π₂ : κ₂ → κ) (α : Fin n → κ → ℕ) (α' : Fin n' → κ → ℕ) {S : (κ₂ × Fin m₂ → ℂ) → Prop}
    {G : (Fin m₂ → ℂ) × (Fin m → ℂ) → Prop} {G' : (Fin m₂ → ℂ) × (Fin m' → ℂ) → Prop}
    (l : Fintype.card κ ≤ Z ∧ Fintype.card κ₂ ≤ Z ∧ n ≤ Z ∧ n' ≤ Z ∧ m ≤ Z ∧ m' ≤ Z ∧ m₂ ≤ Z) (a : ∀ i k, α i k ≤ Z) (a' : ∀ i k, α' i k ≤ Z)
    (s : bounded_automorphy_condition Z S) (g : bounded_automorphy_condition Z G) (g' : bounded_automorphy_condition Z G') : bounded_automorphy_condition (A 1 Z) fun w : (Fin n × Fin m → ℂ) × (Fin n' × Fin m' → ℂ) =>
      ∃ (c c' : κ → ℂ) (η : Fin m₂ → ℂ) (t : Fin m → ℂ) (t' : Fin m' → ℂ), S (fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧ G (η, t) ∧ G' (η, t') ∧
        (∀ i, w.1 i = (∏ k, c k ^ α i.1 k) * t i.2) ∧ ∀ i, w.2 i = (∏ k, c' k ^ α' i.1 k) * t' i.2 := by
  obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr, count_le_succ_height_mul_pi, height_succ_le_pow_two, base_le_threshold⟩ := l
  have : ScaleDominates (det_102 z) (Fintype.card κ) 0 := ⟨l1⟩
  have : ScaleDominates (det_102 z) (Fintype.card κ₂) 0 := ⟨exists_square_decomposition_of_quartic⟩
  have : ScaleDominates (det_102 z) n 0 := ⟨exi_119⟩
  have : ScaleDominates (det_102 z) n' 0 := ⟨exists_affine_fourth_power_repr⟩
  have : ScaleDominates (det_102 z) m 0 := ⟨count_le_succ_height_mul_pi⟩
  have : ScaleDominates (det_102 z) m' 0 := ⟨height_succ_le_pow_two⟩
  have : ScaleDominates (det_102 z) m₂ 0 := ⟨base_le_threshold⟩
  have : ∀ i k, ScaleDominates (det_102 z) (α i k) 0 := fun i k => ⟨a i k⟩
  have : ∀ i k, ScaleDominates (det_102 z) (α' i k) 0 := fun i k => ⟨a' i k⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 z) s).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 z) g).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 z) g').comp
  exact bounded_relation_estimate z
theorem admissible_of_bounded_matrix_tests {g r M : ℕ} (a : g ≤ Z) (b : r ≤ Z) (c : M ≤ Z) : Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M) ≤ A 1 Z :=
  have : ScaleDominates (det_102 z) g 0 := ⟨a⟩
  have : ScaleDominates (det_102 z) r 0 := ⟨b⟩
  have : ScaleDominates (det_102 z) M 0 := ⟨c⟩
  (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul (Fintype.card_option.trans_le (Nat.succ_le_succ
    ((Fintype.card_subtype_le _).trans_eq (by simp)))) (by simp)).trans (bound_of_contains_special_linear z ((r * r + 1) * M ^ (g + g))))

end ArithmeticAlgebra.ArithmeticCoordinates_1
