import P.DifferentialValuationEstimate_M36587
import P.NormSqMulPowLeSumOfSquares_M51527
import P.IsIntegralOfPrimeLocalTests_M53432

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.RecursiveDegreeBounds.FilteredCoefficientConditions
open MvPolynomial hiding funext
open evaluation_unit_subgroup.PolynomialLocusMeasures (IsSymplecticLatticeComparison has_normalized_inverse_data root_algebra_compatibility)
open UniformBounds_1.UniformPolynomialBounds hiding prime_degree_bounds_map_cast_int_matrix paired_bounds_of_parity_reduction paired_bounds_of_iterate_le
variable {k ι : Type} [Field k] [Fintype ι]
def associated_submodule (k ι σ κ : Type) [Field k] (D c : ℕ) : Prop := ∀ (Z : Set (ι → k)) (w : MvPolynomial (ι ⊕ σ) k) (f : κ → MvPolynomial (ι ⊕ σ) k),
  OrthogonalParitySystem D Z → w.totalDegree ≤ D → (∀ j, (f j).totalDegree ≤ D) → has_normalized_inverse_data c {z | ∃ x ∈ Z, ∃ s, eval (Sum.elim x s) w ≠ 0 ∧ z = fun j => eval (Sum.elim x s) (f j)}
theorem prime_degree_bounds_map_cast_int_matrix {σ κ : Type} [Fintype σ] [Fintype κ] {D c : ℕ} (recursive_bound_iff_norm_le : recursive_degree_bound_1 k (D + 1) c) (l : Fintype.card ι + Fintype.card σ + Fintype.card κ + Fintype.card κ ≤ D + 1) : associated_submodule k ι σ κ D c := by
  intro Z w f int_109 hw hf
  have := recursive_bound_iff_norm_le ((ι ⊕ σ) ⊕ κ) κ ({A : MvPolynomial ι k // A.totalDegree ≤ D ∧ ∀ y ∈ Z, eval y A = 0} ⊕ κ) .inr
    (Sum.elim (fun A => rename (.inl ∘ .inl) A.1) fun j => X (.inr j) - rename .inl (f j)) (rename .inl w) (by simpa only [Fintype.card_sum] using l) (by
      rintro (A | j)
      · exact (totalDegree_rename_le _ _).trans (A.2.1.trans D.le_succ)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (Nat.le_add_left _ _))
          ((totalDegree_rename_le _ _).trans ((hf j).trans D.le_succ)))) ((totalDegree_rename_le _ _).trans (hw.trans D.le_succ))
  convert this using 1
  ext z
  constructor
  · rintro ⟨x, hx, s, h0, rfl⟩
    refine ⟨Sum.elim (Sum.elim x s) _, ⟨?_, (eval_rename _ _ _).trans_ne h0⟩, rfl⟩
    rintro (A | j)
    · exact (eval_rename _ _ _).trans (A.2.2 x hx)
    · simp [eval_rename]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨(v ∘ .inl) ∘ .inl, int_109 _ fun A a b => by simpa only [Sum.elim_inl, eval_rename, Function.comp_assoc] using h1 (.inl ⟨A, a, b⟩), (v ∘ .inl) ∘ .inr, ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨(eval_rename _ _ _).symm.trans_ne h2, funext fun j => by simpa [eval_rename, sub_eq_zero] using h1 (.inr j)⟩

variable [DecidableEq ι] [IsAlgClosed k] [CharZero k]
theorem paired_bounds_of_parity_reduction (u : Finset ι) (p : Set (ι → k) → Prop) (hp : ∀ Z W, W ⊆ Z → p Z → p W) {M e B : ℕ} (he : associated_submodule k ι (ι ⊕ ι) ι M e) (l : M ≤ e) (H : ∀ Z, OrthogonalParitySystem e Z → p Z → linear_transform_condition u Z → PairedRepresentationBounds B Z) (c : ℕ) :
    c * 2 ≤ M → ∀ Z R, OrthogonalParitySystem M Z → p Z → R ≠ 0 → R.totalDegree < c → (∀ x ∈ Z, zero_free_polydisc_iff_ring_bifiltration u x R = 0) → PairedRepresentationBounds (2 ^ c * (B + e + 1)) Z := by
  induction c with
  | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    intro hM Z R int_109 h_lt_1165 tendsto_inv_pow_at_top_zero hc hR
    have lb : B + e + 1 ≤ 2 ^ c * (B + e + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [pow_succ', mul_assoc, two_mul]
    generalize 2 ^ c * (B + e + 1) = vector_submodule_of_matrix at ih lb ⊢
    have sub : ∀ S, S ≠ 0 → S.totalDegree < c → PairedRepresentationBounds vector_submodule_of_matrix {x ∈ Z | zero_free_polydisc_iff_ring_bifiltration u x S = 0} := fun S s0 hS => ih (by omega) _ S
      (fun x hx => ⟨int_109 x fun A a b => hx A (by omega) fun y hy => b y hy.1, translated_vanishing_of_degree_test u (fun y hy => hy.2) fun A a => hx A (by omega)⟩)
      (hp _ _ (fun _ => And.left) h_lt_1165) s0 hS fun _ => And.right
    by_cases un : IsUnit R
    · exact .aeval_zero_of_universal_vanishing fun x hx => (un.map (zero_free_polydisc_iff_ring_bifiltration u x)).ne_zero (hR x hx)
    rcases irreducible_or_factor un with ir | ⟨a, b, ha, hb, rfl⟩
    · by_cases d0 : pderiv none R = 0
      · obtain ⟨q, rfl⟩ := exists_embedding_transcendental_image d0
        exact (H Z (int_109.mono l) h_lt_1165 ⟨q, fun z => tendsto_inv_pow_at_top_zero (by rw [z, map_zero]), hR⟩).mono (by omega)
      have d1 := aev_100 none R
      have d2 := localized_indicator_weight_sub_eq tendsto_inv_pow_at_top_zero un
      have matrix_reduction_of_auxiliary_bounds : OrthogonalParitySystem e (IsSymplecticLatticeComparison {x ∈ Z | zero_free_polydisc_iff_ring_bifiltration u x (pderiv none R) ≠ 0}) := by
        have := he Z _ (fun i => X (.inl i)) (int_109.mono (by omega)) ((finrank_adjoin_le_card_of_galois_labels _ (total_degree_gen_le_two u (fun i => X (.inl i)) (fun j => X (.inr j))
          (fun _ => (totalDegree_X _).le) fun _ => (totalDegree_X _).le) (pderiv none R)).trans (by omega)) fun _ => (totalDegree_X _).le.trans (by omega)
        simp only [ev, map_gen, eval_X, Sum.elim_inl, Sum.elim_inr, exists_and_right, ← and_assoc, exists_eq_right', Ne, ← not_forall, ← translate_eq_zero_iff_eval_gen] at this
        exact fun x hx => this x fun A a b => hx A a fun y hy => hy A b
      have le : IsSymplecticLatticeComparison {x ∈ Z | zero_free_polydisc_iff_ring_bifiltration u x (pderiv none R) ≠ 0} ⊆ Z := fun x hx => int_109 x fun A _ b => hx A fun y hy => b y hy.1
      have g : PairedRepresentationBounds vector_submodule_of_matrix (IsSymplecticLatticeComparison {x ∈ Z | zero_free_polydisc_iff_ring_bifiltration u x (pderiv none R) ≠ 0}) := by
        by_cases d : linear_transform_condition u {x ∈ Z | zero_free_polydisc_iff_ring_bifiltration u x (pderiv none R) ≠ 0}
        · exact (H _ matrix_reduction_of_auxiliary_bounds (hp _ _ le h_lt_1165) (d.imp fun q hq => ⟨hq.1, fun x hx => translated_vanishing_of_degree_test u hq.2 fun A _ => hx A⟩)).mono (by omega)
        · obtain ⟨⟨x, hx⟩, ite_101⟩ := minimal_relation_of_independent_eval u ir.prime (fun x hx => ⟨hR x hx.1, hx.2⟩) d
          refine ⟨{_}, by rw [Set.encard_singleton]; exact Nat.one_le_cast.2 (by omega), Set.sUnion_singleton _, ?_⟩
          rintro _ rfl
          exact ⟨⟨⟨x, fun A a => a x hx⟩, fun A B h => (ite_101 A B fun y hy => h y fun A a => a y hy).imp (fun a y hy => hy A a) fun a y hy => hy B a⟩,
            matrix_reduction_of_auxiliary_bounds.mono (by omega)⟩
      convert g.homogeneous_ideal_linear_specialization (sub _ d0 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (em' _).imp (fun h A a => a x ⟨hx, h⟩) fun h => ⟨hx, h⟩) (Set.union_subset le fun _ => And.left)
    · have a0 := left_ne_zero_of_mul tendsto_inv_pow_at_top_zero
      have exi_122 := right_ne_zero_of_mul tendsto_inv_pow_at_top_zero
      have d1 := localized_indicator_weight_sub_eq a0 ha
      have d2 := localized_indicator_weight_sub_eq exi_122 hb
      rw [totalDegree_mul_of_isDomain a0 exi_122] at hc
      convert (sub a a0 (by omega)).homogeneous_ideal_linear_specialization (sub b exi_122 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (mul_eq_zero.1 ((map_mul _ a b).symm.trans (hR x hx))).imp (And.intro hx) (And.intro hx))
        (Set.union_subset (fun _ => And.left) fun _ => And.left)

theorem paired_bounds_of_iterate_le {g₀ : ℕ → ℕ} (recursive_bound_iff_norm_le : ∀ σ, recursive_degree_bound_1 k σ (g₀ σ)) (T n : ℕ) : ∀ δ, 7 * Fintype.card ι + 2 ≤ δ → (normalized_coordinate_ratio g₀)^[n] δ ≤ T → ∀ Z : Set (ι → k), OrthogonalParitySystem δ Z → {u | ¬ linear_transform_condition u Z}.ncard < n → PairedRepresentationBounds (norm_sq_mul_pow_le_sum_of_squares T n) Z := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro δ hδ hT Z int_109 hn
    have he : associated_submodule k ι (ι ⊕ ι) (Option (ι ⊕ ι)) δ (g₀ (δ + 1)) := prime_degree_bounds_map_cast_int_matrix (recursive_bound_iff_norm_le _) (by simp only [Fintype.card_sum, Fintype.card_option]; omega)
    have h_le_7708 : normalized_coordinate_ratio g₀ δ ≤ T := (log_quadratic_bound g₀ n _).trans hT
    have exists_uniform_length_of_degree_growth : δ + (g₀ (δ + 1) + 1) * 2 ≤ normalized_coordinate_ratio g₀ δ := Nat.le_add_left _ _
    have h2 : associated_submodule k ι (ι ⊕ ι) ι (δ + (g₀ (δ + 1) + 1) * 2) (normalized_coordinate_ratio g₀ δ) := fun Z w f a b d x hx =>
      prime_degree_bounds_map_cast_int_matrix (recursive_bound_iff_norm_le _) (by simp only [Fintype.card_sum]; omega) Z w f a b d x fun A q => hx A (q.trans (Nat.le_add_right _ _))
    have hB := fun u : Finset ι => paired_bounds_of_parity_reduction u (fun Z : Set (ι → k) => ({v | ¬ linear_transform_condition v Z} \ {u}).ncard < n)
      (fun Z W l h => lt_of_le_of_lt (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left fun v (wed_100 : ¬ linear_transform_condition v W) (d : linear_transform_condition v Z) =>
        wed_100 (d.imp fun _ a => ⟨a.1, fun x hx => a.2 x (l hx)⟩))) h) h2 exists_uniform_length_of_degree_growth
      (fun Z a b d => ih _ (by omega) hT Z a (lt_of_le_of_lt (Set.ncard_le_ncard (Set.subset_sdiff_singleton Set.Subset.rfl fun z => z d)) b)) (g₀ (δ + 1) + 1) (Nat.le_add_left _ _)
    by_cases d : linear_transform_condition ∅ Z
    · obtain ⟨c, c0, hc⟩ := d
      refine .aeval_zero_of_universal_vanishing fun x hx => c0 (Eq.trans ?_ (hc x hx))
      rw [zero_free_polydisc_iff_ring_bifiltration, aeval_rename]
      refine (aeval_X_left_apply c).symm.trans (congrArg (aeval · c) (funext ?_))
      rintro (j | j) <;> simp [gen]
    obtain ⟨u, hu, homogeneous_relation_matrix⟩ := Set.exists_max_image {u | ¬ linear_transform_condition u Z} Finset.card (Set.toFinite _) ⟨∅, d⟩
    obtain ⟨R, tendsto_inv_pow_at_top_zero, hR⟩ := rel u fun i hi => by_contra fun a => Nat.not_succ_le_self _ ((Finset.card_insert_of_notMem hi).ge.trans (homogeneous_relation_matrix _ a))
    obtain ⟨z, hz⟩ : ∃ z, eval z R ≠ 0 := by_contra fun a => tendsto_inv_pow_at_top_zero (MvPolynomial.funext fun z => (not_not.1 (not_exists.1 a z)).trans (map_zero _).symm)
    have := he Z 1 (gen u (fun i => X (.inl i)) fun j => X (.inr j)) int_109 (by simp) (fun o => (total_degree_gen_le_two u _ _
      (fun _ => (totalDegree_X _).le) (fun _ => (totalDegree_X _).le) o).trans (by omega)) z
    simp only [map_gen, eval_X, Sum.elim_inl, Sum.elim_inr] at this
    by_contra g
    refine hz (this (fun A a b => by_contra fun a0 => g ((hB u Z A (int_109.mono (by omega)) ?_ (fun z => a0 (by rw [z, map_zero])) (Nat.lt_succ_of_le a) fun x hx =>
      (translate_eq_zero_iff_eval_gen u x A).2 fun s => b _ ⟨x, hx, s, by simp, rfl⟩).mono (specializes_of_normalized_monomials (by omega) h_le_7708 n))) R ?_)
    · exact (Set.ncard_sdiff_singleton_lt_of_mem hu).trans_le (Nat.le_of_lt_succ hn)
    · rintro _ ⟨x, hx, s, -, rfl⟩
      exact (translate_eq_zero_iff_eval_gen u x R).1 (hR x hx) s

end UniformPoints_1.RecursiveDegreeBounds.FilteredCoefficientConditions
namespace UniformPoints_1.RecursiveDegreeBounds
open MvPolynomial
theorem valuation_extension_of_ideal_bounds : UniformPoints_1.intermediate_field_continuity_condition := by
  rintro ⟨c, hc, recursive_bound_iff_norm_le⟩
  refine ⟨_, norm_compare_local_sections_le hc, ?_⟩
  rintro σ k _ _ _ N l Z ⟨T, hT, e⟩
  obtain ⟨𝒵, h1, h2, h3⟩ := FilteredCoefficientConditions.paired_bounds_of_iterate_le (fun s => recursive_bound_iff_norm_le s k) _ (2 ^ σ + 1) (7 * σ + 2) (by rw [Fintype.card_fin]; omega) le_rfl Z
    (fun x hx => e.ge fun A hA => hx A ((hT A hA).trans (by omega)) fun y hy => e.le hy A hA) (Nat.lt_succ_of_le ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos l)))
  generalize norm_sq_mul_pow_le_sum_of_squares _ _ = B at h1 h3 ⊢
  refine ⟨𝒵, h1, h2, fun W hW => ⟨⟨⟨{A | ∀ y ∈ W, eval y A = 0}, Set.Subset.antisymm (fun x hx => ⟨h2.le ⟨W, hW, hx⟩, fun A hA => hA x hx⟩)
    fun x hx => (h3 W hW).2 x fun A _ hA => hx.2 A hA⟩, (h3 W hW).1⟩, {A | A.totalDegree ≤ B ∧ ∀ y ∈ W, eval y A = 0}, fun A hA => hA.1,
    Set.Subset.antisymm (fun x hx A hA => hA.2 x hx) fun x hx => (h3 W hW).2 x fun A a b => hx A ⟨a, b⟩⟩⟩
end UniformPoints_1.RecursiveDegreeBounds
