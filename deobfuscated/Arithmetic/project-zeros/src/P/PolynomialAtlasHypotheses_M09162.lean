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

theorem image_from_cols_eq_sup (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit)
    (U' : κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (Matrix.fromCols v v') (Sum.elim U U') = is_unit_of_specialized_block_matrix v U ⊔ is_unit_of_specialized_block_matrix v' U' := by
  simp only [is_unit_of_specialized_block_matrix, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem block_matrix_sup (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    is_unit_of_specialized_block_matrix v (fun i => U i ⊔ U' i) = is_unit_of_specialized_block_matrix v U ⊔ is_unit_of_specialized_block_matrix v U' := by
  simp only [is_unit_of_specialized_block_matrix, homogeneous_gradient_estimate, subspace_correspondence_map_sup]
  rw [← Finset.sup_sup]
  rfl

theorem image_const_eq_pow {v : Matrix ρ κ R} (h : matrix_row_condition v) (V : M.Sub Unit) : is_unit_of_specialized_block_matrix v (fun _ => V) =
    V.pow ρ := by
  have e : Sub.wei_100 (fun _ : κ => V) = V.pow (Unit × κ) := ext_apply_of_mem fun x => by
    rw [mem_weighted_product_iff, aeval_mem_submodule_pow, Prod.forall]
    exact ⟨fun hx _ j => hx j, fun hx j => hx () j⟩
  obtain ⟨s, hs⟩ := h
  rw [block_subspace_eq_map_product, e]
  refine map_pow_of_row_condition ⟨fun q j => s q.2 j, fun j j' => ?_⟩ V
  simp [← hs j j', Fintype.sum_prod_type, HMul.hMul, dotProduct]

private theorem matrix_image_le_pow (v : Matrix ρ κ R) (V : M.Sub Unit) : is_unit_of_specialized_block_matrix v (fun _ => V) ≤ V.pow ρ :=
  Finset.sup_le fun i _ => by
    have h := map_pow_le_pow_1 (M := M) (Matrix.of fun j (_ : Unit) => v j i) V
    rwa [pow_unit_1] at h

private theorem comp_sum_elim {α β γ δ : Type} (f : γ → δ) (g : α → γ) (h : β → γ) :
    (fun i => f (Sum.elim g h i)) = Sum.elim (fun i => f (g i)) fun i => f (h i) := by
  funext i
  cases i <;> rfl

private theorem matrix_row_condition_one [DecidableEq ρ] : matrix_row_condition (1 : Matrix ρ ρ R) :=
  ⟨1, fun j j' => by by_cases h : j = j' <;> simp [h]⟩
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
  rw [R.shift_shift_2, neg_add_eq_sub, ← neg_sub φ ϑ]; rfl

theorem atlas_antitone : Antitone R.Pol_101 := fun φ φ' h => by
  rw [← sub_sub_cancel φ' φ, R.parameter_sub_eq_shift]
  exact R.mono (τ.le_directional_difference _ (sub_nonneg.2 h) _)

theorem subspace_transform_pair (ϑ : ℝ) (p : T × ℝ) : R.measure_singleton_eq_zero (τ.transform_pair ϑ p) =
    R.U (τ.sh ϑ p.1) ⊔ R.Pol_101 (p.2 - ϑ) := rfl

theorem transform_origin_eq_neg (ϑ : ℝ) : R.measure_singleton_eq_zero (τ.transform_pair ϑ (τ.o, 0)) = R.Pol_101 (-ϑ) := by
  simp [measure_singleton_eq_zero, transform_pair, Pol_101]

theorem subspace_origin : R.measure_singleton_eq_zero (τ.o, 0) = R.Pol_101 0 := by
  simp [measure_singleton_eq_zero, Pol_101, u_shift_zero]

theorem relative_measure_eq_of_le {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (is_unit_of_specialized_block_matrix v (fun i => R.U (l i)) ⊔ (R.Pol_101 φ).pow ρ) ((R.Pol_101 φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  have wed_100 := R.value φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => τ.sh (-φ) τ.o)
  rwa [τ.rank_from_cols_identity φ φ' h v l, comp_sum_elim, image_from_cols_eq_sup, image_const_eq_pow matrix_row_condition_one] at wed_100

theorem relative_measure_pow_eq_card_mul_sub {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.Pol_101 φ).pow ρ) ((R.Pol_101 φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  have h' := R.relative_measure_eq_of_le h (0 : Matrix ρ Empty ℤ) Empty.elim
  rwa [τ.rank_eq_zero_of_is_empty, zero_add, is_unit_of_specialized_block_matrix, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq] at h'

theorem rel_parameter_eq {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.Pol_101 φ) (R.Pol_101 φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [pow_unit_1] using R.relative_measure_pow_eq_card_mul_sub (ρ := Unit) h

theorem rel_parameter_ne_top (φ φ' : ℝ) : R.N.rel (R.Pol_101 φ) (R.Pol_101 φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · simp [R.rel_parameter_eq h]
  · simp [R.N.ree_100 (R.atlas_antitone h)]

theorem theta_trace_to_real_eq_sub (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.Pol_101 φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h := R.value φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l
  have ho : matrix_row_condition (fun _ _ : Unit => (1 : ℤ)) := ⟨1, fun _ _ => by
    simp [HMul.hMul, dotProduct]
    rfl⟩
  rwa [image_const_eq_pow ho, pow_unit_1, pow_unit_1] at h

theorem paired_matrix_relation_bound (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (is_unit_of_specialized_block_matrix v fun i => R.measure_singleton_eq_zero (τ.transform_pair ϑ (a i))) ((R.Pol_101 (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v)
          (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  have wed_100 := R.value (φ - ϑ) (Matrix.fromCols v v)
    fun i => τ.sh ϑ (Sum.elim (fun i => (a i).1) (fun i => τ.sh (-(a i).2) τ.o) i)
  rw [τ.rank_shift_eq, comp_sum_elim (fun x => R.U (τ.sh ϑ x)), image_from_cols_eq_sup, ← block_matrix_sup] at wed_100
  simp only [← R.parameter_sub_eq_shift] at wed_100
  exact wed_100

theorem eventually_parameter_le_transform (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.Pol_101 (φ - ϑ) ≤ R.measure_singleton_eq_zero (τ.transform_pair ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => le_sup_of_le_right
      (R.atlas_antitone (sub_le_sub_right h ϑ))

private theorem measure_map_polynomial_power_eq (ϑ φ : ℝ) {μ ν : Type} [Fintype μ] [Fintype ν]
    (t : Matrix μ (Unit × ν) ℤ)
    (a : ν → T × ℝ) :
        R.N.rel ((Sub.wei_100 fun j => R.measure_singleton_eq_zero (τ.transform_pair ϑ (a j))).map t) ((R.Pol_101 (φ - ϑ)).pow μ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols (fun j i => t j ((), i)) fun j i => t j ((), i))
        (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) :=
  block_subspace_eq_map_product (M := R.N.toint_102) (fun j i => t j ((), i)) _ ▸ R.paired_matrix_relation_bound ϑ φ _ a

theorem transformed_power_identity (e : MatrixExpression ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair ϑ)) ((R.Pol_101 (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, hkp, he⟩ := e.exists_invertible_matrix_of_composition
  constructor
  intro ϑ
  filter_upwards [eventually_all.2 fun j => R.eventually_parameter_le_transform ϑ (a j)] with φ hφ
  have hV : (R.Pol_101 (φ - ϑ)).pow (Unit × Fin n) ≤ Sub.wei_100 fun j => R.measure_singleton_eq_zero (τ.transform_pair ϑ (a j)) :=
    fun x hx => mem_weighted_product_iff.2 fun j => hφ j (aeval_mem_submodule_pow.1 hx ((), j))
  have h := R.N.relation_map_from_rows hkp hV
  rw [measure_map_polynomial_power_eq R, measure_map_polynomial_power_eq R] at h
  rw [he]
  exact ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top,
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (h.trans (add_comm _ _)).symm⟩

theorem matrix_expression_eval_transform (ϑ h_loc_19482 : ℝ) (e e' : MatrixExpression ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair ϑ)) (e'.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair ϑ)) =
      R.N.rel (e.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair h_loc_19482)) (e'.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair h_loc_19482)) := by
  classical
  obtain ⟨c, hc⟩ := R.transformed_power_identity e
  obtain ⟨d, hd⟩ := R.transformed_power_identity (.presentation_condition_combine 1 e e')
  have key : ∀ s, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair s)) (e'.eval (R.measure_singleton_eq_zero ∘ τ.transform_pair s)) = c φ - d φ :=
          fun s => by
    filter_upwards [hc s, hd s, MatrixExpression.eventually_pow_le_eval (V := fun φ => R.Pol_101 (φ - s))
      (U := fun _ => R.measure_singleton_eq_zero ∘ τ.transform_pair s) (fun p => R.eventually_parameter_le_transform s p) (.presentation_condition_combine 1 e e')]
      with φ hc' hd' hle
    simp only [MatrixExpression.eval, comap_valuation_eq_one_iff_3] at hd' hle
    have h := R.N.rel_add hle inf_le_left
    rw [hc'.2, hd'.2] at h
    rw [← R.N.rel_inf_right, ENNReal.eq_sub_of_add_eq hd'.1 h.symm]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key h_loc_19482)).exists
  rw [h, h']

theorem transform_pair_zero (p : T × ℝ) : R.measure_singleton_eq_zero (τ.transform_pair 0 p) = R.measure_singleton_eq_zero p := by
  rw [R.subspace_transform_pair, R.u_shift_zero, sub_zero]
  rfl

def exists_common_power_bound : PointedSubmoduleFlow R.N (T × ℝ) where
  U := R.measure_singleton_eq_zero
  o := (τ.o, 0)
  σ := τ.transform_pair
  isom s _ _ e e' := by
    simpa only [Function.comp_def, R.transform_pair_zero] using R.matrix_expression_eval_transform s 0 e e'
  map_add_action s t p := by
    simp only [measure_singleton_eq_zero, transform_pair, R.shift_shift_2, sub_sub, add_comm t s]
  finite_matrix_identity_3 := R.transform_pair_zero
  fin p := by
    rw [R.subspace_origin, measure_singleton_eq_zero]
    refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, R.rel_parameter_ne_top p.2 0⟩)
      (by simpa only [sup_idem] using R.N.rel_sup_le_add (R.U p.1) (R.Pol_101 0) (R.Pol_101 p.2) (R.Pol_101 0)),
      ne_top_of_le_ne_top (R.rel_parameter_ne_top 0 p.2) (R.N.rel_antitone_right_1 _ le_sup_right)⟩
    rw [R.theta_trace_to_real_eq_sub]; exact ENNReal.ofReal_ne_top
  chain s hs p := sup_le_sup (R.mono (τ.le_directional_difference s hs p.1)) (R.atlas_antitone (sub_le_self _ hs))
  rel_action_origin s hs := by
    rw [R.transform_origin_eq_neg, R.subspace_origin, R.rel_parameter_eq (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem transform_neg_phase (p : T × ℝ) : R.N.SquareCornerBounds atTop (fun _ => R.measure_singleton_eq_zero p) fun φ : ℝ => R.Pol_101 (-φ) := by
  refine RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_of_tendsto_zero
      (f := fun φ => ENNReal.ofReal (τ.r (-φ) (fun _ _ : Unit => 1) fun _ => p.1)) ?_ ?_
  · simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (τ.weighted_witness_tendsto_zero p.1)).comp
      tendsto_neg_atTop_atBot
  · filter_upwards [eventually_ge_atTop (-p.2)] with φ h
    have h' := R.N.rel_sup_le_add (R.U p.1) (R.Pol_101 (-φ)) (R.Pol_101 p.2) (R.Pol_101 (-φ))
    rwa [sup_idem, R.N.ree_100 (R.atlas_antitone (show -φ ≤ p.2 by linarith)), add_zero, R.theta_trace_to_real_eq_sub] at h'

theorem inertia_action_of_finite_order : R.exists_common_power_bound.canonical_sublattice_family.SublatticeShiftAndTailConditions := by
  refine R.exists_common_power_bound.inertia_action_of_finite_order (fun p => (R.transform_neg_phase p).mono (.of_forall fun _ => le_rfl)
    (.of_forall fun φ => (R.transform_origin_eq_neg φ).ge)) fun p => RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 ?_
  filter_upwards [eventually_ge_atTop p.2] with φ h
  exact (R.transform_origin_eq_neg _).trans_le (le_sup_of_le_right ((neg_neg φ).symm ▸ R.atlas_antitone h))

theorem canonical_sublattice_eq_pow (φ : ℝ) (ρ : Type) [Fintype ρ] : R.exists_common_power_bound.canonical_sublattice_family.sublattice_at_level φ ρ = (R.Pol_101 φ).pow ρ := by
  rw [PointedSubmoduleFlow.canonical_sublattice_eq_pow]
  exact congrArg _ ((R.transform_origin_eq_neg _).trans (by rw [neg_neg]))

theorem rank_join_sub_card_mul (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.exists_common_power_bound.canonical_sublattice_family.compact_chart_density_gluing (is_unit_of_specialized_block_matrix v (fun i => R.U (l i)) ⊔ (R.Pol_101 φ).pow ρ) =
        τ.r φ v l - Fintype.card ρ * φ := by
  classical
  have hO : R.measure_singleton_eq_zero (τ.sh (-φ) τ.o, φ) = R.Pol_101 φ := sup_idem _
  have hA : is_unit_of_specialized_block_matrix v (fun i => R.U (l i)) ⊔ (R.Pol_101 φ).pow ρ ∈ R.exists_common_power_bound.canonical_sublattice_family.L ρ := by
    have e := image_from_cols_eq_sup (M := R.N.toint_102) v (1 : Matrix ρ ρ ℤ) (fun i => R.U (l i) ⊔ R.Pol_101 φ)
        fun _ => R.Pol_101 φ
    rw [image_const_eq_pow matrix_row_condition_one, block_matrix_sup, sup_assoc, sup_eq_right.2 (matrix_image_le_pow v _)]
        at e
    rw [← e]
    exact R.exists_common_power_bound.canonical_sublattice_family.matrix_image_mem (row_condition_from_cols_identity v)
      (Sum.rec (fun i => R.exists_common_power_bound.gen.1 (l i, φ)) fun _ => hO ▸ R.exists_common_power_bound.gen.1 _)
  have hB : (R.Pol_101 φ).pow ρ ∈ R.exists_common_power_bound.canonical_sublattice_family.L ρ := by
    rw [← R.canonical_sublattice_eq_pow]; exact (R.exists_common_power_bound.canonical_sublattice_family.shift (-φ) ρ ⟨_, R.exists_common_power_bound.canonical_sublattice_family.mem_valuation_subring_of_is_integral_2 ρ⟩).2
  have h_loc_21411 : R.exists_common_power_bound.canonical_sublattice_family.compact_chart_density_gluing ((R.Pol_101 φ).pow ρ) = -φ * Fintype.card ρ := by
    rw [← R.canonical_sublattice_eq_pow, CommensurableSublatticeFamily.sublattice_at_level, CommensurableSublatticeFamily.density_shift, CommensurableSublatticeFamily.map_origin_eq_zero, zero_add]
  have h := CommensurableSublatticeFamily.density_sub_eq_relative_difference ⟨_, hA⟩ ⟨_, hB⟩
  dsimp only at h
  erw [R.relative_measure_eq_of_le le_rfl, R.N.ree_100 le_sup_right, sub_self, mul_zero, add_zero,
    ENNReal.toReal_ofReal (τ.radius_nonneg φ v l), ENNReal.toReal_zero, h_loc_21411] at h
  linear_combination (norm := ring1!) h
end FilteredMatrixRank
end OrderedShiftAction

end Ari_102
