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
  {A : finite_window x w} {CompatibleTorsionAction : finite_index_family_3 J PrimeAdicLiftingHypotheses T x w} (exists_unique_adic_variable_lift : PrimeAdicLiftingHypotheses ↪ T) (em : CompatibleLevelCorrespondences x ↪ Fin w) (e : (Option (arithmetic_compatibility_of_three_comparisons x) ⊕ PrimitiveIdempotentData x) ⊕ T ↪ T')

lemma level_correspondence_lifting_of_reindex (r : Bool × BranchedFiberData x w → ι) : joint_weight_filtration (x * w) fun z : ι → F => LevelCorrespondenceLifting fun q => z (r q) := by
  simpa [LevelCorrespondenceLifting] using joint_weight_filtration_forall fun k : BranchedFiberData x w => joint_weight_filtration_ternary (.exists_complex_lattice_realization (r (false, k))) (.exists_complex_lattice_realization (r (true, k))) (.exists_complex_lattice_realization (r (true, k)))
    fun a b _ => a = b

lemma joint_filtration_column_bound (hA : ∀ b, joint_weight_filtration s (A b)) (c : Bool ⊕ PrimeAdicLiftingHypotheses → ι) (u : period_block_projection x w → ι) (σ : HomogeneousMonomialCircuit x w → ι) (y : BranchedFiberData x w → ι)
    (t : Bool × BranchedFiberData x w → ι) : joint_weight_filtration (200 * (s + x * w + card (period_block_projection x w) + card (HomogeneousMonomialCircuit x w))) fun z : ι → F =>
      exists_scaled_comparison_maps A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have : Nonempty ι := ⟨c (.inl true)⟩
  have a : ∀ b, joint_weight_filtration s fun z : ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .exists_complex_lattice_realization _)
  exact growth_le_of_power_bound (joint_weight_filtration_ite (.exists_complex_lattice_realization _) (joint_weight_filtration_ite (.exists_complex_lattice_realization _) (a _) ((a _).mul (level_correspondence_lifting_of_reindex t)))
    ((joint_weight_filtration_and (joint_weight_eq_indicator (fun _ => .exists_complex_lattice_realization _) fun _ => .const _) (joint_weight_eq_indicator (fun _ => .exists_complex_lattice_realization _) fun _ => .const _)).mul (level_correspondence_lifting_of_reindex t)))
    (by omega)

lemma residual_independence_of_coordinate_equations {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    joint_weight_filtration (card Q) fun z => algebraic_independent_of_adjoin_eq_top ((fun q => z (f q)) = g z) := by
  refine (joint_weight_filtration_forall (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => indicator_congr funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [joint_weight_filtration_ternary (.exists_complex_lattice_realization (f q)) (.exists_complex_lattice_realization (f q)) (.exists_complex_lattice_realization (f q)) fun a _ _ => a = 0,
    joint_weight_filtration_ternary (.exists_complex_lattice_realization (f q)) (.exists_complex_lattice_realization a) (.exists_complex_lattice_realization b) fun a b c => a = b * c]

lemma joint_filtration_family_bound (hA : ∀ b, joint_weight_filtration s (A b)) (hL : ∀ κ, joint_weight_filtration s' (CompatibleTorsionAction κ)) :
    joint_weight_filtration (card (Bool × BoundedLieFiltration J x) + (card (Bool × BoundedLieFiltration J x) +
      (card J * (200 * (s + x * w + card (period_block_projection x w) + card (HomogeneousMonomialCircuit x w))) + card (PrimitiveIdempotentData x) * s'))) (galois_double_theta_translate A CompatibleTorsionAction) := by
  refine (residual_independence_of_coordinate_equations _ ?_).mul ((residual_independence_of_coordinate_equations (ι := adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((joint_weight_filtration_prod fun j => joint_filtration_column_bound (ι := adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w) hA (fun k => .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (joint_weight_filtration_prod fun κ : PrimitiveIdempotentData x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .exists_complex_lattice_realization _

lemma support_projector_successor_pair (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, LieSupportProjector (i + 1) (i + 1 + 1) (CompatibleTorsionAction κ y) ∧ isi_100 D (CompatibleTorsionAction κ y) ≤ 2 ^ s') (z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F) :
    LieSupportProjector i (i + 2) (galois_double_theta_translate A CompatibleTorsionAction z) ∧ isi_100 D (galois_double_theta_translate A CompatibleTorsionAction z) ≤ 2 ^ (card J * (2 * s) + card (PrimitiveIdempotentData x) * s') := by
  refine ⟨(is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (((residue_weight_card_le hA _ _).1.mono le_rfl (by omega)).mul
    (LieSupportProjector.witt_filtration_finset_prod fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [galois_double_theta_translate, mul_comm, differential_height_data_of_coordinates_1, mul_comm (algebraic_independent_of_adjoin_eq_top _), pow_add]
  exact indicator_product_bound (indicator_product_bound (nonarchimedean_matrix_mul_bound.trans (mul_le_mul (residue_weight_card_le hA _ _).2 (product_height_le fun κ => (hL ..).2)
    (matrix_norm_nonneg ..) (by positivity))) _) _

lemma row_entry_depends_on_one_coordinate (q : theta_pair_condition J x × ((Bool ⊕ T') ⊕ Fin w)) : depends_on_one_coordinate fun z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F => commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z q := by
  have : Nonempty (adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine depends_product e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .exists_complex_lattice_realization _
    | exact depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => .exists_complex_lattice_realization _) fun _ => .const _

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
