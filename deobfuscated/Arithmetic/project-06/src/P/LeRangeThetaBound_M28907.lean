module

public import P.UltrametricThetaTorsionCriterion_M02369

@[expose] public section

open Bornology Real
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteIntegration_1

theorem block_angle_weight_add (θ : ℝ) (p q : double_block_equiv) : block_angle_weight θ (p + q) = block_angle_weight θ p + block_angle_weight θ q := by
  simp only [block_angle_weight, PiLp.add_apply]; ring

theorem block_angle_weight_sub (θ : ℝ) (p q : double_block_equiv) : block_angle_weight θ (p - q) = block_angle_weight θ p - block_angle_weight θ q := by
  simp only [block_angle_weight, PiLp.sub_apply]; ring

theorem block_angle_weight_smul (θ t : ℝ) (p : double_block_equiv) : block_angle_weight θ (t • p) = t * block_angle_weight θ p := by
  simp only [block_angle_weight, PiLp.smul_apply, smul_eq_mul]; ring

theorem block_angle_weight_zero (θ : ℝ) : block_angle_weight θ 0 = 0 := by simp [block_angle_weight]

theorem angle_weight_pair (θ a b : ℝ) : block_angle_weight θ !₂[a, b] = a * cos θ + b * sin θ := by simp [block_angle_weight]

theorem angle_weight_add_pi (θ : ℝ) (p : double_block_equiv) : block_angle_weight (θ + π) p = -block_angle_weight θ p := by
  simp only [block_angle_weight, cos_add_pi, sin_add_pi]; ring

theorem lp_norm_sq_eq_integral (p : double_block_equiv) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem norm_eq_sqrt_sum_sq (p : double_block_equiv) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← lp_norm_sq_eq_integral, sqrt_sq (norm_nonneg p)]

theorem abs_block_angle_weight_le_norm (θ : ℝ) (p : double_block_equiv) : |block_angle_weight θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [lp_norm_sq_eq_integral, block_angle_weight]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem block_angle_weight_le_add_dist_1 (θ : ℝ) (p q : double_block_equiv) : block_angle_weight θ p ≤ block_angle_weight θ q + dist p q := by
  have h := (le_abs_self _).trans (abs_block_angle_weight_le_norm θ (p - q))
  rw [block_angle_weight_sub, ← dist_eq_norm] at h
  linarith

theorem continuous_block_parameter (p : double_block_equiv) : Continuous fun θ => block_angle_weight θ p := by
  unfold block_angle_weight; fun_prop

theorem continuous_block_angle_weight (θ : ℝ) : Continuous (block_angle_weight θ) := by
  unfold block_angle_weight; fun_prop

theorem block_angle_weight_le_add_dist (θ θ' : ℝ) (p : double_block_equiv) : block_angle_weight θ p ≤ block_angle_weight θ' p + 2 * ‖p‖ * dist θ θ' := by
  have key : ∀ (i : Fin 2) (x : ℝ), |x| ≤ |θ - θ'| → p i * x ≤ ‖p‖ * |θ - θ'| := fun i x hx =>
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (PiLp.norm_apply_le p i) hx (abs_nonneg _) (norm_nonneg _)
  have h0 := key 0 _ (abs_cos_sub_cos_le θ θ')
  have h1 := key 1 _ (abs_sin_sub_sin_le θ θ')
  rw [Real.dist_eq, block_angle_weight, block_angle_weight]
  linarith

section sets
variable {K K' : Set double_block_equiv} {θ : ℝ}

theorem bdd_above_block_angle_weight (hK : IsBounded K) (θ : ℝ) : BddAbove (block_angle_weight θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans ((abs_block_angle_weight_le_norm θ p).trans (hR p hp))

theorem theta_value_le_uniform_bound (hK : IsBounded K) {p : double_block_equiv} (hp : p ∈ K) (θ : ℝ) : block_angle_weight θ p ≤ ultrametric_theta_torsion_criterion K θ :=
  le_csSup (bdd_above_block_angle_weight hK θ) ⟨p, hp, rfl⟩

theorem torsion_bound_of_weight_bound (eva_108 : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, block_angle_weight θ p ≤ c) : ultrametric_theta_torsion_criterion K θ ≤ c :=
  csSup_le (eva_108.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

theorem torsion_function_empty : ultrametric_theta_torsion_criterion ∅ = fun _ => 0 := by
  funext θ; simp [ultrametric_theta_torsion_criterion]

theorem ultrametric_theta_criterion_mono (h : K ⊆ K') (eva_108 : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) : ultrametric_theta_torsion_criterion K θ ≤ ultrametric_theta_torsion_criterion K' θ :=
  torsion_bound_of_weight_bound eva_108 fun _ hp => theta_value_le_uniform_bound hK' (h hp) θ

theorem theta_support_singleton (p : double_block_equiv) (θ : ℝ) : ultrametric_theta_torsion_criterion {p} θ = block_angle_weight θ p := by simp [ultrametric_theta_torsion_criterion]

theorem theta_torsion_periodic (K : Set double_block_equiv) : Function.Periodic (ultrametric_theta_torsion_criterion K) (2 * π) := fun θ => by
  have : block_angle_weight (θ + 2 * π) = block_angle_weight θ := by
    funext p; simp only [block_angle_weight, cos_add_two_pi, sin_add_two_pi]
  rw [ultrametric_theta_torsion_criterion, ultrametric_theta_torsion_criterion, this]

theorem continuous_of_bounded_set (hK : IsBounded K) : Continuous (ultrametric_theta_torsion_criterion K) := by
  rcases K.eq_empty_or_nonempty with rfl | eva_108
  · rw [torsion_function_empty]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' => torsion_bound_of_weight_bound eva_108 fun p hp => ?_).continuous
  have h1 := block_angle_weight_le_add_dist θ θ' p
  have h2 := theta_value_le_uniform_bound hK hp θ'
  have h3 := mul_le_mul_of_nonneg_right (hR p hp) (dist_nonneg (x := θ) (y := θ'))
  linarith

open Pointwise in
theorem theta_criterion_add (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (K + K') θ = ultrametric_theta_torsion_criterion K θ + ultrametric_theta_torsion_criterion K' θ := by
  have himage : block_angle_weight θ '' (K + K') = block_angle_weight θ '' K + block_angle_weight θ '' K' :=
    Set.image_image2_distrib (block_angle_weight_add θ)
  rw [ultrametric_theta_torsion_criterion, himage, csSup_add (h.image _) (bdd_above_block_angle_weight hK θ) (h'.image _) (bdd_above_block_angle_weight hK' θ)]
  rfl

open Pointwise in
theorem theta_support_smul (K : Set double_block_equiv) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : ultrametric_theta_torsion_criterion (t • K) θ = t * ultrametric_theta_torsion_criterion K θ := by
  have himage : block_angle_weight θ '' (t • K) = t • block_angle_weight θ '' K := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => block_angle_weight_smul θ t p
  rw [ultrametric_theta_torsion_criterion, himage, Real.sSup_smul_of_nonneg ht]
  rfl

theorem theta_support_convex_hull (hK : IsBounded K) : ultrametric_theta_torsion_criterion (convexHull ℝ K) = ultrametric_theta_torsion_criterion K := by
  rcases K.eq_empty_or_nonempty with rfl | eva_108
  · rw [convexHull_empty]
  funext θ
  refine le_antisymm (torsion_bound_of_weight_bound eva_108.convexHull fun p hp => ?_)
    (ultrametric_theta_criterion_mono (subset_convexHull ℝ K) eva_108 (isBounded_convexHull.2 hK) θ)
  have coefficient_linear_map_3 : IsLinearMap ℝ (block_angle_weight θ) := ⟨block_angle_weight_add θ, block_angle_weight_smul θ⟩
  exact convexHull_min (fun q hq => theta_value_le_uniform_bound hK hq θ) (convex_halfSpace_le coefficient_linear_map_3 (ultrametric_theta_torsion_criterion K θ)) hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem is_bounded_range_block (y : V → double_block_equiv) : IsBounded (Set.range y) := (Set.finite_range y).isBounded

theorem le_range_theta_bound (y : V → double_block_equiv) (v : V) (θ : ℝ) : block_angle_weight θ (y v) ≤ ultrametric_theta_torsion_criterion (Set.range y) θ :=
  theta_value_le_uniform_bound (is_bounded_range_block y) ⟨v, rfl⟩ θ

omit [Fintype V] in
theorem range_bound_le [Nonempty V] {y : V → double_block_equiv} {c : ℝ} (h : ∀ v, block_angle_weight θ (y v) ≤ c) :
    ultrametric_theta_torsion_criterion (Set.range y) θ ≤ c :=
  torsion_bound_of_weight_bound (Set.range_nonempty y) (by rintro _ ⟨v, rfl⟩; exact h v)

theorem continuous_range_criterion (y : V → double_block_equiv) : Continuous (ultrametric_theta_torsion_criterion (Set.range y)) :=
  continuous_of_bounded_set (is_bounded_range_block y)

omit [Fintype V] in
theorem support_range_eq_sup (y : V → double_block_equiv) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [ultrametric_theta_torsion_criterion, ← Set.range_comp]
  rfl

theorem torsion_function_translate [Nonempty V] (y : V → double_block_equiv) (c : double_block_equiv) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range fun v => y v + c) θ = ultrametric_theta_torsion_criterion (Set.range y) θ + block_angle_weight θ c := by
  refine le_antisymm (range_bound_le fun v => ?_) (le_sub_iff_add_le.1 (range_bound_le fun v => ?_))
  · rw [block_angle_weight_add]
    exact add_le_add_left (le_range_theta_bound y v θ) _
  · rw [le_sub_iff_add_le, ← block_angle_weight_add]
    exact le_range_theta_bound (fun v => y v + c) v θ

theorem weight_insert_eq_max [Nonempty V] (y : V → double_block_equiv) (b : double_block_equiv) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range fun o : Option V => o.elim b y) θ = max (block_angle_weight θ b) (ultrametric_theta_torsion_criterion (Set.range y) θ) := by
  refine le_antisymm (range_bound_le ?_) (max_le ?_ (range_bound_le fun v => ?_))
  · rintro (_ | v)
    · exact le_max_left _ _
    · exact (le_range_theta_bound y v θ).trans (le_max_right _ _)
  · exact le_range_theta_bound (fun o : Option V => o.elim b y) none θ
  · exact le_range_theta_bound (fun o : Option V => o.elim b y) (some v) θ

theorem pair_angle_weight_eq_max (p q : double_block_equiv) (θ : ℝ) : ultrametric_theta_torsion_criterion (Set.range ![p, q]) θ = max (block_angle_weight θ p) (block_angle_weight θ q) := by
  refine le_antisymm (range_bound_le fun i => ?_)
    (max_le (le_range_theta_bound ![p, q] 0 θ) (le_range_theta_bound ![p, q] 1 θ))
  fin_cases i <;> simp

theorem triple_weight_eq_max (p q r : double_block_equiv) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range ![p, q, r]) θ = max (block_angle_weight θ p) (max (block_angle_weight θ q) (block_angle_weight θ r)) := by
  refine le_antisymm (range_bound_le fun i => ?_) (max_le (le_range_theta_bound ![p, q, r] 0 θ)
    (max_le (le_range_theta_bound ![p, q, r] 1 θ) (le_range_theta_bound ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end Ari_102.FiniteConfigurations.FiniteIntegration_1
