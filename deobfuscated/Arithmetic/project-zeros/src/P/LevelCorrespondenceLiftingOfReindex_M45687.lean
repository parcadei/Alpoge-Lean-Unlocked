module

public import P.NormalizedWeightCoordinates_M66759

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteIncidence
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J PrimeAdicLiftingHypotheses T T' ι : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype T] [Fintype T']
  {A : finite_window x w} {CompatibleTorsionAction : finite_index_family_3 J PrimeAdicLiftingHypotheses T x w} (exists_unique_adic_variable_lift : PrimeAdicLiftingHypotheses ↪ T) (em : CompatibleLevelCorrespondences x ↪ Fin w)
  (e : (Option (arithmetic_compatibility_of_three_comparisons x) ⊕ PrimitiveIdempotentData x) ⊕ T ↪ T')

lemma level_correspondence_lifting_of_reindex (r : Bool × BranchedFiberData x w → ι) : joint_weight_filtration (x * w) fun z : ι → F => LevelCorrespondenceLifting fun q => z (r q) :=
  (joint_weight_filtration_forall fun k => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (r (false, k))) (depends_on_one_coordinate.exists_complex_lattice_realization (r (true, k))) (depends_on_one_coordinate.exists_complex_lattice_realization (r (false, k)))
    fun a b _ => a = b).mono (by simp) fun _ => rfl

lemma joint_filtration_column_bound (hA : ∀ b, joint_weight_filtration s (A b)) (c : Bool ⊕ PrimeAdicLiftingHypotheses → ι) (u : period_block_projection x w → ι) (σ : HomogeneousMonomialCircuit x w → ι)
    (y : BranchedFiberData x w → ι) (t : Bool × BranchedFiberData x w → ι) :
    joint_weight_filtration (200 * (s + x * w + card (period_block_projection x w) + card (HomogeneousMonomialCircuit x w))) fun z : ι → F =>
      exists_scaled_comparison_maps A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k))
        fun k => z (t k) := by
  have h0 {Q : Type} [Fintype Q] (f : Q → ι) : joint_weight_filtration (card Q) fun z => algebraic_independent_of_adjoin_eq_top (∀ q, z (f q) = 0) :=
    (joint_weight_filtration_forall fun q => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (f q)) (depends_on_one_coordinate.exists_complex_lattice_realization (f q)) (depends_on_one_coordinate.exists_complex_lattice_realization (f q))
      fun a _ _ => a = 0).mono (by simp) fun _ => rfl
  have hB (b) : joint_weight_filtration s fun z => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) :=
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact depends_on_one_coordinate.exists_complex_lattice_realization _)
  refine (joint_weight_filtration_ite (depends_on_one_coordinate.exists_complex_lattice_realization (c (.inl true))) (joint_weight_filtration_ite (depends_on_one_coordinate.exists_complex_lattice_realization (c (.inl false))) (hB false)
    ((hB true).mul (level_correspondence_lifting_of_reindex t))) (((h0 u).eve_100 (h0 σ)).mul (level_correspondence_lifting_of_reindex t))).mono (by omega) fun z => ?_
  simp only [exists_scaled_comparison_maps, funext_iff, Pi.zero_apply]

lemma residual_independence_of_coordinate_equations {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    joint_weight_filtration (card Q) fun z => algebraic_independent_of_adjoin_eq_top ((fun q => z (f q)) = g z) :=
  (joint_weight_filtration_forall (p := fun q z => z (f q) = g z q) fun q => (h q).elim
    (fun h => (joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (f q)) (depends_on_one_coordinate.exists_complex_lattice_realization (f q)) (depends_on_one_coordinate.exists_complex_lattice_realization (f q)) fun a _ _ => a = 0).mono
      le_rfl fun z => by rw [h z])
    fun ⟨a, b, h⟩ => (joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (f q)) (depends_on_one_coordinate.exists_complex_lattice_realization a) (depends_on_one_coordinate.exists_complex_lattice_realization b) fun p r t => p = r * t).mono
      le_rfl fun z => by rw [h z]).mono (by simp) fun _ => indicator_congr funext_iff.symm

lemma joint_filtration_family_bound (hA : ∀ b, joint_weight_filtration s (A b)) (hL : ∀ κ, joint_weight_filtration s' (CompatibleTorsionAction κ)) :
    joint_weight_filtration (card (Bool × BoundedLieFiltration J x) + (card (Bool × BoundedLieFiltration J x) +
      (card J * (200 * (s + x * w + card (period_block_projection x w) + card (HomogeneousMonomialCircuit x w))) + card (PrimitiveIdempotentData x) * s')))
      (galois_double_theta_translate A CompatibleTorsionAction) := by
  refine joint_weight_filtration_congr ((residual_independence_of_coordinate_equations (fun q => .inr (.inr q)) ?_).mul
    ((residual_independence_of_coordinate_equations (fun q => .inl (.inr (.inr q))) ?_).mul ((joint_weight_filtration_prod fun j => joint_filtration_column_bound hA _ _ _ _ _).mul
      (joint_weight_filtration_prod fun κ => (hL κ.2).comp ?_)))) fun z => rfl
  all_goals first
    | rintro ⟨_, _ | _⟩ <;> first | exact .inl fun _ => rfl | exact .inr ⟨_, _, fun _ => rfl⟩
    | rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact depends_on_one_coordinate.exists_complex_lattice_realization _

lemma support_projector_successor_pair (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, LieSupportProjector (i + 1) (i + 1 + 1) (CompatibleTorsionAction κ y) ∧ isi_100 D (CompatibleTorsionAction κ y) ≤ 2 ^ s')
    (z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F) :
    LieSupportProjector i (i + 2) (galois_double_theta_translate A CompatibleTorsionAction z) ∧ isi_100 D (galois_double_theta_translate A CompatibleTorsionAction z) ≤ 2 ^ (card J * (2 * s) + card (PrimitiveIdempotentData x) * s') := by
  have e (p) (a : DifferentialHeightData) : isi_100 D (algebraic_independent_of_adjoin_eq_top p * a) ≤ isi_100 D a :=
    nonarchimedean_matrix_mul_bound.trans (mul_le_of_le_one_left (matrix_norm_nonneg ..) (integral_bound_le_one p))
  unfold galois_double_theta_translate RootedDirectionSystem differential_height_data_of_coordinates_1
  constructor
  · refine (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.mul ?_ ?_))
    · exact (residue_weight_card_le hA _ _).1.mono le_rfl (by omega)
    · exact LieSupportProjector.witt_filtration_finset_prod fun κ _ => (hL κ.2 _).1.mono (by omega) (by omega)
  · refine (e _ _).trans ((e _ _).trans (nonarchimedean_matrix_mul_bound.trans ?_))
    rw [pow_add]
    refine mul_le_mul (residue_weight_card_le hA _ _).2 ?_ (matrix_norm_nonneg ..) (by positivity)
    exact product_height_le fun κ => (hL κ.2 _).2

lemma row_entry_depends_on_one_coordinate (q : theta_pair_condition J x × ((Bool ⊕ T') ⊕ Fin w)) :
    depends_on_one_coordinate fun z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F => commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z q := by
  have : Nonempty (adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine depends_product e _ (fun p => ?_) q
  rcases p with ⟨⟨_ | _, _⟩ | _, ((_ | _) | _) | _⟩ <;>
    first | exact depends_on_one_coordinate.exists_complex_lattice_realization _ | exact depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.const _

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
