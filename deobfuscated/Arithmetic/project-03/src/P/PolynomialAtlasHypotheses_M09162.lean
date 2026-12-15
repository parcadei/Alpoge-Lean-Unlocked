module

public import P.RadiusNonneg_M69624
public import P.InertiaActionOfFiniteOrder_M15592

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102
universe u
open int_102 int_102.Sub MatrixExpression

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem image_from_cols_eq_sup (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (Matrix.fromCols v v') (Sum.elim U U') = is_unit_of_specialized_block_matrix v U ⊔ is_unit_of_specialized_block_matrix v' U' := by
  rw [is_unit_of_specialized_block_matrix, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem block_matrix_sup (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    is_unit_of_specialized_block_matrix v (fun i => U i ⊔ U' i) = is_unit_of_specialized_block_matrix v U ⊔ is_unit_of_specialized_block_matrix v U' := by
  rw [block_subspace_eq_map_product, block_subspace_eq_map_product, block_subspace_eq_map_product, weighted_product_sup]
  exact Sub.subspace_correspondence_map_sup _ _ _

theorem image_const_eq_pow {v : Matrix ρ κ R} (h : matrix_row_condition v) (V : M.Sub Unit) : is_unit_of_specialized_block_matrix v (fun _ => V) = V.pow ρ := by
  have hpi : wei_100 (fun _ : κ => V) = V.pow (Unit × κ) :=
    ext_apply_of_mem fun x => by simp only [mem_weighted_product_iff, aeval_mem_submodule_pow, Prod.forall, Unique.forall_iff]
  obtain ⟨s, hs⟩ := h
  rw [block_subspace_eq_map_product, hpi]
  refine map_pow_of_row_condition ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩ V
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_unique _)
end int_102.Sub

namespace OrderedShiftAction
variable {T : Type} [Preorder T] {τ : OrderedShiftAction T}

def transform_pair (τ : OrderedShiftAction T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace FilteredMatrixRank
variable (R : τ.FilteredMatrixRank) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def Pol_101 (φ : ℝ) : R.N.toint_102.Sub Unit := R.U (τ.sh (-φ) τ.o)
def measure_singleton_eq_zero (p : T × ℝ) : R.N.toint_102.Sub Unit := R.U p.1 ⊔ R.Pol_101 p.2

theorem shift_shift_2 (ϑ h_loc_19482 : ℝ) (l : T) : R.U (τ.sh h_loc_19482 (τ.sh ϑ l)) = R.U (τ.sh (ϑ + h_loc_19482) l) :=
  le_antisymm (R.mono (τ.homogeneous_circuit_transfer ϑ h_loc_19482 l).1) (R.mono (τ.homogeneous_circuit_transfer ϑ h_loc_19482 l).2)

theorem u_shift_zero (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.eq_zero_of_disjoint_supports l)) (R.mono (τ.le_directional_difference 0 le_rfl l))

theorem parameter_sub_eq_shift (φ ϑ : ℝ) : R.Pol_101 (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [shift_shift_2, Pol_101, neg_sub, sub_eq_neg_add]

theorem atlas_antitone : Antitone R.Pol_101 := fun φ φ' h => by
  have := R.mono (τ.le_directional_difference (φ' - φ) (sub_nonneg.2 h) (τ.sh (-φ') τ.o))
  rwa [← parameter_sub_eq_shift, sub_sub_cancel] at this

theorem subspace_transform_pair (ϑ : ℝ) (p : T × ℝ) : R.measure_singleton_eq_zero (τ.transform_pair ϑ p) = R.U (τ.sh ϑ p.1) ⊔ R.Pol_101 (p.2 - ϑ) := rfl

theorem transform_origin_eq_neg (ϑ : ℝ) : R.measure_singleton_eq_zero (τ.transform_pair ϑ (τ.o, 0)) = R.Pol_101 (-ϑ) := by
  rw [subspace_transform_pair, zero_sub, Pol_101, neg_neg, sup_idem]

theorem subspace_origin : R.measure_singleton_eq_zero (τ.o, 0) = R.Pol_101 0 := by
  rw [measure_singleton_eq_zero, Pol_101, neg_zero, u_shift_zero, sup_idem]

theorem relative_measure_eq_of_le {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (is_unit_of_specialized_block_matrix v (fun i => R.U (l i)) ⊔ (R.Pol_101 φ).pow ρ) ((R.Pol_101 φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  rw [← τ.rank_from_cols_identity φ φ' h, ← R.value, ← image_const_eq_pow (v := 1) (row_condition_iff_right_inverse.2 ⟨1, one_mul _⟩),
    ← image_from_cols_eq_sup]
  congr 2
  funext i
  cases i <;> rfl

theorem relative_measure_pow_eq_card_mul_sub {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.Pol_101 φ).pow ρ) ((R.Pol_101 φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  simpa [is_unit_of_specialized_block_matrix, τ.rank_eq_zero_of_is_empty] using R.relative_measure_eq_of_le h (0 : Matrix ρ Empty ℤ) Empty.elim

theorem rel_parameter_eq {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.Pol_101 φ) (R.Pol_101 φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [pow_unit_1] using R.relative_measure_pow_eq_card_mul_sub (ρ := Unit) h

theorem rel_parameter_ne_top (φ φ' : ℝ) : R.N.rel (R.Pol_101 φ) (R.Pol_101 φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · rw [R.rel_parameter_eq h]; exact ENNReal.ofReal_ne_top
  · rw [R.N.ree_100 (R.atlas_antitone h)]; exact ENNReal.zero_ne_top

theorem theta_trace_to_real_eq_sub (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.Pol_101 φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h : matrix_row_condition (Matrix.of fun _ _ : Unit => (1 : ℤ)) := ⟨Matrix.of fun _ _ => 1, by simp [Matrix.mul_apply]⟩
  have wed_100 := R.value φ (Matrix.of fun _ _ : Unit => (1 : ℤ)) fun _ => l
  rwa [image_const_eq_pow h, pow_unit_1, pow_unit_1] at wed_100

theorem paired_matrix_relation_bound (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (is_unit_of_specialized_block_matrix v fun i => R.measure_singleton_eq_zero (τ.transform_pair ϑ (a i))) ((R.Pol_101 (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v) (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  rw [← τ.rank_shift_eq φ ϑ, ← R.value]
  simp only [subspace_transform_pair, block_matrix_sup, ← image_from_cols_eq_sup]
  congr 2
  funext i
  cases i
  exacts [rfl, R.parameter_sub_eq_shift _ _]

theorem eventually_parameter_le_transform (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.Pol_101 (φ - ϑ) ≤ R.measure_singleton_eq_zero (τ.transform_pair ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => (R.atlas_antitone (sub_le_sub_right h ϑ)).trans le_sup_right

theorem transformed_power_identity (e : MatrixExpression ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair ϑ)) ((R.Pol_101 (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, h_loc_462, he⟩ := e.exists_invertible_matrix_of_composition.{0}
  have hlo_136 : ∀ {μ : Type} [Fintype μ] (v : Matrix μ (Unit × Fin n) ℤ), ∃ c : ℝ → ℝ, ∀ ϑ φ,
      R.N.rel ((wei_100 fun j => R.measure_singleton_eq_zero (τ.transform_pair ϑ (a j))).map v) ((R.Pol_101 (φ - ϑ)).pow μ) = ENNReal.ofReal (c φ) :=
    fun v => ⟨_, fun ϑ φ => (congrArg (R.N.rel · _) (block_subspace_eq_map_product (fun j i => v j ((), i)) _).symm).trans
      (R.paired_matrix_relation_bound ϑ φ _ a)⟩
  obtain ⟨c, hc⟩ := hlo_136 (Matrix.fromRows k p)
  obtain ⟨c', hc'⟩ := hlo_136 k
  refine ⟨fun φ => ENNReal.ofReal (c φ) - ENNReal.ofReal (c' φ), fun ϑ => ?_⟩
  refine (eventually_all.2 fun j => R.eventually_parameter_le_transform ϑ (a j)).mono fun φ hφ =>
    ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hle : (R.Pol_101 (φ - ϑ)).pow (Unit × Fin n) ≤ wei_100 fun j => R.measure_singleton_eq_zero (τ.transform_pair ϑ (a j)) :=
    fun x hx => mem_weighted_product_iff.2 fun j => hφ j (aeval_mem_submodule_pow.1 hx ((), j))
  have h := R.N.relation_map_from_rows h_loc_462 hle
  rw [hc, hc'] at h
  rw [he]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans h.symm)

theorem matrix_expression_eval_transform (ϑ h_loc_19482 : ℝ) (e e' : MatrixExpression ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair ϑ)) (e'.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair ϑ)) =
      R.N.rel (e.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair h_loc_19482)) (e'.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair h_loc_19482)) := by
  classical
  obtain ⟨c, hc⟩ := R.transformed_power_identity e
  obtain ⟨c', hc'⟩ := R.transformed_power_identity (.presentation_condition_combine 1 e e')
  have key : ∀ ϑ, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair ϑ)) (e'.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair ϑ)) = c φ - c' φ := fun ϑ => by
    filter_upwards [hc ϑ, hc' ϑ, (MatrixExpression.presentation_condition_combine 1 e e').eventually_pow_le_eval (U := fun _ => R.measure_singleton_eq_zero ∘ τ.transform_pair ϑ)
      (R.eventually_parameter_le_transform ϑ)] with φ h h' hle
    rw [eval, Sub.comap_valuation_eq_one_iff_3] at h' hle
    rw [← h.2, R.N.rel_add hle inf_le_left, h'.2, ENNReal.add_sub_cancel_right h'.1, R.N.rel_inf_right]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key h_loc_19482)).exists
  rw [h, h']

theorem transform_pair_zero (p : T × ℝ) : R.measure_singleton_eq_zero (τ.transform_pair 0 p) = R.measure_singleton_eq_zero p := by
  rw [subspace_transform_pair, u_shift_zero, sub_zero, measure_singleton_eq_zero]

def exists_common_power_bound : PointedSubmoduleFlow R.N (T × ℝ) where
  U := R.measure_singleton_eq_zero
  o := (τ.o, 0)
  σ := τ.transform_pair
  isom s _ _ e e' := by
    rw [R.matrix_expression_eval_transform s 0, show R.measure_singleton_eq_zero ∘ τ.transform_pair 0 = R.measure_singleton_eq_zero from funext R.transform_pair_zero]
  map_add_action s t p := by
    simp only [measure_singleton_eq_zero, transform_pair, shift_shift_2, sub_sub, add_comm s t]
  finite_matrix_identity_3 := R.transform_pair_zero
  fin p := by
    rw [subspace_origin]
    refine ⟨ne_top_of_le_ne_top ?_ (by simpa [measure_singleton_eq_zero] using R.N.rel_sup_le_add (R.U p.1) (R.Pol_101 0) (R.Pol_101 p.2) (R.Pol_101 0)),
      ne_top_of_le_ne_top (R.rel_parameter_ne_top 0 p.2) (R.N.rel_antitone_right_1 _ le_sup_right)⟩
    exact ENNReal.add_ne_top.2 ⟨R.theta_trace_to_real_eq_sub 0 p.1 ▸ ENNReal.ofReal_ne_top, R.rel_parameter_ne_top _ _⟩
  chain s hs p := sup_le_sup (R.mono (τ.le_directional_difference s hs _)) (R.atlas_antitone (sub_le_self _ hs))
  rel_action_origin s hs := by rw [transform_origin_eq_neg, subspace_origin, R.rel_parameter_eq (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem transform_neg_phase (p : T × ℝ) : R.N.SquareCornerBounds atTop (fun _ => R.measure_singleton_eq_zero p) fun φ : ℝ => R.Pol_101 (-φ) := by
  refine RelativeSubmoduleMeasure.SquareCornerBounds.generated_sup_and_bound ?_ (.hei_100 ((eventually_ge_atTop (-p.2)).mono fun φ h => R.atlas_antitone (neg_le.1 h)))
  simpa only [RelativeSubmoduleMeasure.SquareCornerBounds, theta_trace_to_real_eq_sub, ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.tendsto_ofReal ((τ.weighted_witness_tendsto_zero p.1).comp tendsto_neg_atTop_atBot)

theorem inertia_action_of_finite_order : R.exists_common_power_bound.canonical_sublattice_family.SublatticeShiftAndTailConditions := by
  refine R.exists_common_power_bound.inertia_action_of_finite_order (fun p => ?_) fun p => .hei_100 ((eventually_ge_atTop p.2).mono fun φ h => ?_)
  · simpa only [exists_common_power_bound, transform_origin_eq_neg] using R.transform_neg_phase p
  · simp only [exists_common_power_bound, transform_origin_eq_neg, neg_neg]
    exact (R.atlas_antitone h).trans le_sup_right

theorem canonical_sublattice_eq_pow (φ : ℝ) (ρ : Type) [Fintype ρ] : R.exists_common_power_bound.canonical_sublattice_family.sublattice_at_level φ ρ = (R.Pol_101 φ).pow ρ := by
  refine (R.exists_common_power_bound.canonical_sublattice_eq_pow φ ρ).trans (congrArg (pow ρ) ?_)
  simp only [exists_common_power_bound, transform_origin_eq_neg, neg_neg]

theorem rank_join_sub_card_mul (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.exists_common_power_bound.canonical_sublattice_family.compact_chart_density_gluing (is_unit_of_specialized_block_matrix v (fun i => R.U (l i)) ⊔ (R.Pol_101 φ).pow ρ) = τ.r φ v l - Fintype.card ρ * φ := by
  set S := is_unit_of_specialized_block_matrix v (fun i => R.U (l i)) ⊔ (R.Pol_101 φ).pow ρ
  set ψ := max φ 0
  have hφ : φ ≤ ψ := le_max_left _ _
  have h₀ : 0 ≤ ψ := le_max_right _ _
  have hle : (R.Pol_101 ψ).pow ρ ≤ S ⊓ (R.Pol_101 0).pow ρ :=
    le_inf ((span_insert_one_pow_mono (R.atlas_antitone hφ)).trans le_sup_right) (span_insert_one_pow_mono (R.atlas_antitone h₀))
  have h₁ := (R.relative_measure_eq_of_le hφ v l).symm.trans (R.N.rel_add hle inf_le_left)
  have h₂ := (R.relative_measure_pow_eq_card_mul_sub h₀).symm.trans (R.N.rel_add hle inf_le_right)
  rw [R.N.rel_inf_right] at h₁
  rw [inf_comm S, R.N.rel_inf_right, inf_comm] at h₂
  obtain ⟨f₁, f⟩ := ENNReal.add_ne_top.1 (h₁ ▸ ENNReal.ofReal_ne_top)
  obtain ⟨f₂, -⟩ := ENNReal.add_ne_top.1 (h₂ ▸ ENNReal.ofReal_ne_top)
  have e₁ := congrArg ENNReal.toReal h₁
  have e₂ := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add f₁ f, ENNReal.toReal_ofReal
    (add_nonneg (τ.radius_nonneg φ v l) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hφ)))] at e₁
  rw [ENNReal.toReal_add f₂ f, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h₀))] at e₂
  change (R.N.rel S ((R.measure_singleton_eq_zero (τ.o, 0)).pow ρ)).toReal - (R.N.rel ((R.measure_singleton_eq_zero (τ.o, 0)).pow ρ) S).toReal = _
  rw [subspace_origin]
  linarith
end FilteredMatrixRank
end OrderedShiftAction

end Ari_102
