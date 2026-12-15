import P.DistLeOfRareResidueError_M31223
import P.RatioMultiplierMono_M87874

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Module

namespace MatrixKernel
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : Fin_101.{0} ℚ)

def basis_measure_space (_b : Basis n ℚ 𝔽) (M : Fin_101.{0} ℚ) : Type := n → M.W

instance : AddCommGroup (basis_measure_space b M) := inferInstanceAs (AddCommGroup (n → M.W))
instance : Module ℚ (basis_measure_space b M) := inferInstanceAs (Module ℚ (n → M.W))

def basis_scalar_action_1 : 𝔽 →+* Module.End ℚ (basis_measure_space b M) where
  toFun a := arithmeticAction_1 M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, arithmetic_action_one_eq_id]; rfl
  map_mul' a c := by rw [map_mul, arithmetic_action_mul_1]; rfl
  map_zero' := by rw [map_zero, arithmetic_action_zero]; rfl
  map_add' a c := by rw [map_add, arithmetic_action_add]; rfl

instance : Module 𝔽 (basis_measure_space b M) := Module.compHom _ (basis_scalar_action_1 b M)

instance : IsScalarTower ℚ 𝔽 (basis_measure_space b M) :=
  ⟨fun q a w => by
    change (arithmeticAction_1 M.W (Algebra.leftMulMatrix b (q • a))) w =
        q • (arithmeticAction_1 M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, arithmetic_action_smul]
    rfl⟩

variable {ι κ : Type}

def exists_arithmetic_threshold (y : ι → basis_measure_space b M) : ι × n → M.W := fun p => y p.1 p.2

def uncurry_basis_coordinates (x : ι × n → M.W) : ι → basis_measure_space b M := fun i k => x (i, k)

def basis_coordinate_linear_map (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → basis_measure_space b M) where
  toFun := uncurry_basis_coordinates b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrict_scalars_submodule (A : Submodule 𝔽 (ι → basis_measure_space b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (basis_coordinate_linear_map b M ι)

theorem mem_reindexed_submodule_iff {A : Submodule 𝔽 (ι → basis_measure_space b M)} {x : ι × n → M.W} :
    x ∈ restrict_scalars_submodule b M A ↔ uncurry_basis_coordinates b M x ∈ A := Iff.rfl

theorem arithmetic_threshold_base_change [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → basis_measure_space b M) :
    exists_arithmetic_threshold b M (arithmeticAction_1 (basis_measure_space b M) t y) = arithmeticAction_1 M.W (exists_lift_of_reduction b t) (exists_arithmetic_threshold b M y) := by
  funext p
  calc exists_arithmetic_threshold b M (arithmeticAction_1 (basis_measure_space b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : basis_measure_space b M) := rfl
    _ = ∑ i, ∑ l, exists_lift_of_reduction b t p (i, l) • exists_arithmetic_threshold b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2)
          (fun i => (t p.1 i • y i : basis_measure_space b M))
        Finset.univ).trans rfl
    _ = arithmeticAction_1 M.W (exists_lift_of_reduction b t) (exists_arithmetic_threshold b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => exists_lift_of_reduction b t p q • exists_arithmetic_threshold b M y q).symm.trans rfl

theorem restrict_scalars_le_iff {A B : Submodule 𝔽 (ι → basis_measure_space b M)} : restrict_scalars_submodule b M A ≤ restrict_scalars_submodule b M B ↔
    A ≤ B :=
  ⟨fun h y hy => @h (exists_arithmetic_threshold b M y) hy, fun h _ hx => h hx⟩

theorem restrict_scalars_bot : restrict_scalars_submodule b M (⊥ : Submodule 𝔽 (ι → basis_measure_space b M)) = ⊥ := by
  ext x
  rw [mem_reindexed_submodule_iff, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl

theorem restrict_scalars_top : restrict_scalars_submodule b M (⊤ : Submodule 𝔽 (ι → basis_measure_space b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top

theorem restrict_scalars_inf (A B : Submodule 𝔽 (ι → basis_measure_space b M)) :
    restrict_scalars_submodule b M (A ⊓ B) = restrict_scalars_submodule b M A ⊓ restrict_scalars_submodule b M B := by
  ext x
  exact Iff.rfl

theorem restrict_scalars_sup (A B : Submodule 𝔽 (ι → basis_measure_space b M)) :
    restrict_scalars_submodule b M (A ⊔ B) = restrict_scalars_submodule b M A ⊔ restrict_scalars_submodule b M B := by
  ext x
  rw [mem_reindexed_submodule_iff, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨exists_arithmetic_threshold b M y, hy, exists_arithmetic_threshold b M z, hz, congrArg (exists_arithmetic_threshold b M) e⟩
  · rintro ⟨u, hu, v, wed_100, rfl⟩
    exact ⟨uncurry_basis_coordinates b M u, hu, uncurry_basis_coordinates b M v, wed_100, rfl⟩

theorem restrict_scalars_map_action_1 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (A : Submodule 𝔽 (ι → basis_measure_space b M)) :
    restrict_scalars_submodule b M (A.map (arithmeticAction_1 (basis_measure_space b M) t)) =
        (restrict_scalars_submodule b M A).map (arithmeticAction_1 M.W (exists_lift_of_reduction b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨exists_arithmetic_threshold b M y, hy, ?_⟩
    rw [← arithmetic_threshold_base_change, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨uncurry_basis_coordinates b M z, hz, congrArg (uncurry_basis_coordinates b M) (arithmetic_threshold_base_change b M t (uncurry_basis_coordinates b M z))⟩

theorem restrict_scalars_comap [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (B : Submodule 𝔽 (κ → basis_measure_space b M)) :
    restrict_scalars_submodule b M (B.comap (arithmeticAction_1 (basis_measure_space b M) t)) =
        (restrict_scalars_submodule b M B).comap (arithmeticAction_1 M.W (exists_lift_of_reduction b t)) := by
  ext x
  have e := congrArg (uncurry_basis_coordinates b M) (arithmetic_threshold_base_change b M t (uncurry_basis_coordinates b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)

def scalar_stable_submodule [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arithmeticAction_1 M.W (exists_lift_of_reduction b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → basis_measure_space b M) where
  carrier := {y | exists_arithmetic_threshold b M y ∈ S}
  add_mem' hy hz := S.add_mem hy hz
  zero_mem' := S.zero_mem
  smul_mem' a y hy := by
    have h := hS a ⟨_, hy, rfl⟩
    rw [← arithmetic_threshold_base_change, matrix_action_smul, one_matrix_action] at h
    exact h

theorem restrict_scalars_scalar_stable_submodule [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arithmeticAction_1 M.W (exists_lift_of_reduction b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
        restrict_scalars_submodule b M (scalar_stable_submodule b M S hS) = S := by
  ext x
  exact Iff.rfl

theorem restricted_submodule_family_axioms : SubmoduleFamilyAxioms 𝔽 (basis_measure_space b M) fun ι => {A | restrict_scalars_submodule b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change restrict_scalars_submodule b M ⊥ ∈ M.D (ι × n)
    rw [restrict_scalars_bot]
    exact M.bot_mem _
  inf_mem hA hB := by
    change restrict_scalars_submodule b M _ ∈ M.D _
    rw [restrict_scalars_inf]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change restrict_scalars_submodule b M _ ∈ M.D _
    rw [restrict_scalars_sup]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change restrict_scalars_submodule b M _ ∈ M.D _
    rw [restrict_scalars_map_action_1]
    exact M.map_mem _ hA
  mem_comap_of_mem_fixed t _ hB := by
    change restrict_scalars_submodule b M _ ∈ M.D _
    rw [restrict_scalars_comap]
    exact M.mem_comap_of_mem_fixed _ hB

def standard_subspace_system : int_102.{0} 𝔽 := int_102.reindex_bounded_family (basis_measure_space b M) (fun ι => {A | restrict_scalars_submodule b M A ∈ M.D (ι × n)})
    (restricted_submodule_family_axioms b M)

def flatten_submodule (A : (standard_subspace_system b M).Sub ι) : M.Sub (ι × n) := ⟨restrict_scalars_submodule b M A.1, A.2⟩

variable [Fintype ι] [Fintype κ]

theorem flatten_le_iff {A B : (standard_subspace_system b M).Sub ι} : flatten_submodule b M A ≤ flatten_submodule b M B ↔
    A ≤ B :=
  restrict_scalars_le_iff b M

theorem flatten_submodule_monotone : Monotone (flatten_submodule b M (ι := ι)) :=
  fun _ _ h => (flatten_le_iff b M).2 h

theorem flatten_submodule_sup (A B : (standard_subspace_system b M).Sub ι) :
    flatten_submodule b M (A ⊔ B) = flatten_submodule b M A ⊔ flatten_submodule b M B :=
        Subtype.ext (restrict_scalars_sup b M A.1 B.1)

theorem flatten_submodule_inf (A B : (standard_subspace_system b M).Sub ι) :
    flatten_submodule b M (A ⊓ B) = flatten_submodule b M A ⊓ flatten_submodule b M B :=
        Subtype.ext (restrict_scalars_inf b M A.1 B.1)

theorem flatten_submodule_bot : flatten_submodule b M (⊥ : (standard_subspace_system b M).Sub ι) = ⊥ :=
  Subtype.ext (restrict_scalars_bot b M)

theorem flatten_top : flatten_submodule b M (⊤ : (standard_subspace_system b M).Sub ι) = ⊤ :=
  Subtype.ext (restrict_scalars_top b M)

theorem flatten_submodule_map (t : Matrix κ ι 𝔽) (A : (standard_subspace_system b M).Sub ι) :
    flatten_submodule b M (A.map t) = (flatten_submodule b M A).map (exists_lift_of_reduction b t) :=
        Subtype.ext (restrict_scalars_map_action_1 b M t A.1)

theorem flatten_submodule_matrix_bound (t : Matrix κ ι 𝔽) (B : (standard_subspace_system b M).Sub κ) :
    flatten_submodule b M (B.exi_108 t) = (flatten_submodule b M B).exi_108 (exists_lift_of_reduction b t) :=
        Subtype.ext (restrict_scalars_comap b M t B.1)

theorem scalar_map_le_restrict_scalars [DecidableEq ι] (A : Submodule 𝔽 (ι → basis_measure_space b M)) (a : 𝔽) :
    (restrict_scalars_submodule b M A).map (arithmeticAction_1 M.W (exists_lift_of_reduction b (a • (1 : Matrix ι ι 𝔽)))) ≤ restrict_scalars_submodule b M A := by
  rw [← restrict_scalars_map_action_1]
  refine (restrict_scalars_le_iff b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [matrix_action_smul, one_matrix_action]
  exact A.smul_mem a hy

theorem scalar_map_le_flatten [DecidableEq ι] (A : (standard_subspace_system b M).Sub ι) (a : 𝔽) :
    (flatten_submodule b M A).map (exists_lift_of_reduction b (a • (1 : Matrix ι ι 𝔽))) ≤ flatten_submodule b M A :=
  scalar_map_le_restrict_scalars b M A.1 a

theorem exists_flatten_of_scalar_stable [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (exists_lift_of_reduction b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', flatten_submodule b M S' = S :=
  ⟨⟨scalar_stable_submodule b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (restrict_scalars_scalar_stable_submodule b M S.1 hS)) S.2⟩,
    Subtype.ext (restrict_scalars_scalar_stable_submodule b M S.1 hS)⟩

theorem map_le_of_relative_limit {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.rel_triangle_1 _ (A k) B).trans ?_))
  rw [add_comm, ← M.toRelativeSubmoduleMeasure.rel_sup_right_1 (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.toRelativeSubmoduleMeasure.rel_antitone_right_1 B fun x hx => hA k ⟨x, hx, rfl⟩)

theorem exists_flatten_of_tendsto {A : ℕ → (standard_subspace_system b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (flatten_submodule b M (A k)) B + M.rel B (flatten_submodule b M (A k))) atTop
        (𝓝 0)) :
    ∃ B', flatten_submodule b M B' = B := by
  classical
  exact exists_flatten_of_scalar_stable b M B fun a =>
      map_le_of_relative_limit M (fun k => scalar_map_le_flatten b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
theorem inv_card_ne_zero : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

include b in
omit [DecidableEq n] in
theorem inv_card_ne_top : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)

variable (n) in
omit [DecidableEq n] in
theorem isup_ne_top_of_scaled_isup_ne_top {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) :
    (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (inv_card_ne_zero n)])

def subspace_distance_1 (A B : (standard_subspace_system b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (flatten_submodule b M A) (flatten_submodule b M B)

omit [Fintype ι] [Fintype κ] in
theorem transported_relation_axioms : SubobjectDistanceAxioms (standard_subspace_system b M) fun A B => subspace_distance_1 b M A B where
  ree_100 h := by rw [subspace_distance_1, M.ree_100 ((flatten_le_iff b M).2 h), mul_zero]
  rel_inf_right A B := by rw [subspace_distance_1, subspace_distance_1, flatten_submodule_inf, M.rel_inf_right]
  rel_add h h' := by
    rw [subspace_distance_1, subspace_distance_1, subspace_distance_1,
        M.rel_add ((flatten_le_iff b M).2 h) ((flatten_le_iff b M).2 h'),
      mul_add]
  rel_map t A B := by rw [subspace_distance_1, subspace_distance_1, flatten_submodule_sup, flatten_submodule_map, flatten_submodule_matrix_bound,
                        M.rel_map]

def normalized_submodule_measure : RelativeSubmoduleMeasure.{0} 𝔽 := RelativeSubmoduleMeasure.reindex_bounded_family (standard_subspace_system b M) (fun A B => subspace_distance_1 b M A B)
    (transported_relation_axioms b M)

omit [Fintype ι] [Fintype κ] in
theorem restricted_measure_strict_complete : StrictCompleteRelativeMeasure (normalized_submodule_measure b M) where
  strict h := (flatten_le_iff b M).1 (M.strict
      ((mul_eq_zero.1 h).resolve_left (inv_card_ne_zero n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => flatten_submodule b M (A k))
            ((flatten_submodule_monotone b M).comp mono)
          (isup_ne_top_of_scaled_isup_ne_top n (f := fun k => M.rel (flatten_submodule b M (A k)) (flatten_submodule b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := exists_flatten_of_tendsto b M (A := A) (B := B)
            (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (inv_card_ne_top b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => flatten_submodule b M (A k))
          ((flatten_submodule_monotone b M).comp_antitone anti)
          (isup_ne_top_of_scaled_isup_ne_top n (f := fun k => M.rel (flatten_submodule b M (A 0)) (flatten_submodule b M (A k))) fin)
        obtain ⟨B', rfl⟩ := exists_flatten_of_tendsto b M (A := A) (B := B)
            (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (inv_card_ne_top b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (inv_card_ne_top b) (Fin_101.rel_ne_top_of_generic_fiberwise _ _)

def normalized_rank_measure : Fin_101.{0} 𝔽 := Fin_101.reindex_bounded_family (normalized_submodule_measure b M) (restricted_measure_strict_complete b M)

omit [Fintype κ] in
theorem restriction_measure_eq_card_mul (S : (normalized_rank_measure b M).Sub ι) :
    Fin_101.eta_100 (flatten_submodule b M S) = Fintype.card n * Fin_101.eta_100 S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (flatten_submodule b M S) (flatten_submodule b M ⊥)).toReal
  rw [flatten_submodule_bot, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl

def restriction_of_scalars_measure : RestrictionOfScalarsMeasure b M (normalized_rank_measure b M) where
  e _ _ :=
    { toFun := flatten_submodule b M
      map_sup' := flatten_submodule_sup b M
      map_inf' := flatten_submodule_inf b M
      map_top' := flatten_top b M
      map_bot' := flatten_submodule_bot b M }
  eta_100 S := restriction_measure_eq_card_mul b M S
  map t S := flatten_submodule_map b M t S
  comap t S := flatten_submodule_matrix_bound b M t S
  exists_theta_mem_mul_with_smul_identity S hS := exists_flatten_of_scalar_stable b M S hS

end MatrixKernel

open MatrixKernel in
theorem finite_field_matrix_theorem : number_field_prime_condition_48 :=
  fun _ _ _ _ _ _ b M => ⟨normalized_rank_measure b M, ⟨restriction_of_scalars_measure b M⟩⟩

end w_arith.AllDegreesForm_1
