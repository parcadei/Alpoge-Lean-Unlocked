module
public import P.ExistsRingMapsWithNilpotentImages_M46225
public import P.UniformTestBounds_M18542

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace Ari_102.weighted_atlas_transform
namespace ProjectiveResidueMatrices
open int_102.Sub Fin_101 MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K} (c : CoreHypotheses M)

def box_siegel_family_1 (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure HomogeneousMetricData (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (box_siegel_family_1 c m).1
  fix : ∀ w, (fun _ => w) ∈ (box_siegel_family_1 c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, Mri_100.filtration_pair_compatible_1 c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

private theorem projection_fixed_on_range (m : ℤ) (w : M.W) :
    (c.exists_orthogonal_filtration_projections.choose m).1 ((c.exists_orthogonal_filtration_projections.choose m).1 w) = (c.exists_orthogonal_filtration_projections.choose m).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_orthogonal_filtration_projections.choose_spec.1 m)) w

private theorem prod_character_eq_character_sum_1 (w : M.W) : ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, (c.exists_orthogonal_filtration_projections.choose l).1 w = w := by
  simpa using LinearMap.congr_fun (congrArg Subtype.val c.exists_orthogonal_filtration_projections.choose_spec.2.2.1) w

private theorem aeval_sum_eq_zero_iff_coeff {l m : ℤ} (h : l ≠ m) (w : M.W) :
    (c.exists_orthogonal_filtration_projections.choose l).1 ((c.exists_orthogonal_filtration_projections.choose m).1 w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_orthogonal_filtration_projections.choose_spec.2.1 l m h)) w

private theorem orthogonal_projection_apply_eq_zero {P : ℤ → Prop} {l : ℤ} (hl : ¬ P l) {w : M.W} (h : (fun _ => w) ∈
    (⨆ i, ⨆ (_ : P i), int_102.Sub.transform_submodule (c.exists_orthogonal_filtration_projections.choose i) (⊤ : M.Sub Unit)).1) :
    (c.exists_orthogonal_filtration_projections.choose l).1 w = 0 := by
  have hle : (⨆ i, ⨆ (_ : P i), int_102.Sub.transform_submodule (c.exists_orthogonal_filtration_projections.choose i) (⊤ : M.Sub Unit)) ≤
      int_102.Sub.transform_submodule_2 (c.exists_orthogonal_filtration_projections.choose l) ⊥ := iSup₂_le fun i hi => (int_102.Sub.transform_submodule_galois_connection _).le_iff_le.1 (by
    rw [← int_102.Sub.transform_submodule_mul, c.exists_orthogonal_filtration_projections.choose_spec.2.1 l i (fun e => hl (e ▸ hi)), int_102.Sub.transform_zero])
  exact congrFun (int_102.Sub.mem_bot_of_empty_variables.1 (int_102.Sub.mem_transform_iff.1 (hle h))) ()

private theorem generator_step_iff (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step m).1 ↔ ∀ l < m, (c.exists_orthogonal_filtration_projections.choose l).1 w = 0 := by
  rw [c.exists_orthogonal_filtration_projections.choose_spec.2.2.2.2.1 m]
  refine ⟨fun h l hl => orthogonal_projection_apply_eq_zero c (P := fun i => i ≥ m) (not_le.2 hl) h, fun h => ?_⟩
  rw [show (fun _ : Unit => w) = ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ => (c.exists_orthogonal_filtration_projections.choose l).1 w by
    funext; simp [Finset.sum_apply, prod_character_eq_character_sum_1]]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < m
  · simp only [h l hl]; exact Submodule.zero_mem _
  · exact (le_iSup₂ (f := fun i (_ : i ≥ m) => int_102.Sub.transform_submodule (c.exists_orthogonal_filtration_projections.choose i) (⊤ : M.Sub Unit)) l
      (not_lt.1 hl)) ⟨fun _ => w, trivial, rfl⟩

private theorem mem_step_iff_projections_zero (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step ((m : ℝ) + 1)).1 ↔ ∀ l ≤ m, (c.exists_orthogonal_filtration_projections.choose l).1 w = 0 := by
  simpa only [Int.cast_add, Int.cast_one, Int.lt_add_one_iff] using generator_step_iff c (m + 1) w

private theorem filtration_projection_eq_zero_of_lt {m : ℤ} {w : M.W} (h : (fun _ => w) ∈ (c.z'.step (-m)).1) {l : ℤ} (hl : m < l) :
    (c.exists_orthogonal_filtration_projections.choose l).1 w = 0 :=
  orthogonal_projection_apply_eq_zero c (P := fun i => i ≤ m) (not_le.2 hl) (c.exists_orthogonal_filtration_projections.choose_spec.2.2.2.2.2.1 m ▸ h)

private theorem box_siegel_family_eq_projection_range (m : ℤ) : box_siegel_family_1 c m = int_102.Sub.transform_submodule (c.exists_orthogonal_filtration_projections.choose m) ⊤ :=
  (c.exists_orthogonal_filtration_projections.choose_spec.2.2.2.1 m).symm

theorem bounded_lie_equations (m : ℤ) : ∃ π, HomogeneousMetricData c m π := by
  refine ⟨(c.exists_orthogonal_filtration_projections.choose m).1, fun w => box_siegel_family_eq_projection_range c m ▸ ⟨fun _ => w, trivial, rfl⟩, fun w hw => ?_,
    fun w hw => (mem_step_iff_projections_zero c m _).2 fun l hl => ?_, fun w hw => (mem_step_iff_projections_zero c m w).1 hw m le_rfl,
    fun S hS w hw => (c.exists_orthogonal_filtration_projections.choose_spec.2.2.2.2.2.2 S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨v, -, wed_100⟩ := (box_siegel_family_eq_projection_range c m ▸ hw : (fun _ => w) ∈ (int_102.Sub.transform_submodule _ ⊤).1)
    rw [← congrFun wed_100 ()]
    exact projection_fixed_on_range c m (v ())
  · rcases hl.lt_or_eq with hl | rfl
    · rw [map_sub, (generator_step_iff c m w).1 hw l hl, aeval_sum_eq_zero_iff_coeff c hl.ne, sub_zero]
    · rw [map_sub, projection_fixed_on_range, sub_self]

theorem step_inf_box_eq_bot (m : ℤ) : c.z.step (m + 1) ⊓ box_siegel_family_1 c m = ⊥ := by
  refine eq_bot_iff.2 fun v wed_100 => (Submodule.mem_bot K).2 (funext fun u => ?_)
  obtain ⟨h₁, -, h₂⟩ := wed_100
  rw [show v = fun _ => v u from funext fun _ => rfl] at h₁ h₂
  rw [← prod_character_eq_character_sum_1 c (v u)]
  exact Finset.sum_eq_zero fun l _ => (le_or_gt l m).elim ((mem_step_iff_projections_zero c m _).1 h₁ l) (filtration_projection_eq_zero_of_lt c h₂)

theorem box_eq_bot_of_lt {m : ℤ} (h : m < -c.R) : box_siegel_family_1 c m = ⊥ := by
  have h0 : c.exists_orthogonal_filtration_projections.choose m = 0 := by
    calc c.exists_orthogonal_filtration_projections.choose m = c.exists_orthogonal_filtration_projections.choose m * ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R,
        c.exists_orthogonal_filtration_projections.choose l := by rw [c.exists_orthogonal_filtration_projections.choose_spec.2.2.1, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun l hl =>
          c.exists_orthogonal_filtration_projections.choose_spec.2.1 m l (by have := (Finset.mem_Icc.1 hl).1; omega)
  rw [box_siegel_family_eq_projection_range, h0, int_102.Sub.transform_zero]

theorem summed_ratio_bound {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ box_siegel_family_1 c (c.R - i)) : ∑ i ∈ Finset.range N, eta_100 (Y i) ≤ eta_100 T := by
  have h_loc_13319 : ∀ n i, i < n → Y i ≤ c.z.step ((c.R - n : ℤ) + 1) := fun n i hi =>
    (hY i).trans (inf_le_left.trans (c.z.anti (by
      push_cast; linarith [(by exact_mod_cast hi : (i : ℝ) + 1 ≤ n)])))
  have hsum : ∀ n, eta_100 ((Finset.range n).sup Y) = ∑ i ∈ Finset.range n, eta_100 (Y i) := by
    intro n
    induction n with
    | zero => simp [bottom_weight_eq_zero]
    | succ n ih =>
      have hd : Y n ⊓ (Finset.range n).sup Y = ⊥ := by
        refine eq_bot_iff.2 ((inf_le_inf (hY n) (Finset.sup_le fun i hi =>
          h_loc_13319 n i (Finset.mem_range.1 hi))).trans ?_)
        rw [inf_comm]
        exact (step_inf_box_eq_bot c (c.R - n)).le
      have h := weight_sup_add_weight_inf (Y n) ((Finset.range n).sup Y)
      rw [hd, bottom_weight_eq_zero] at h
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, ← ih]; linarith
  rw [← hsum]
  exact ratio_multiplier_mono (Finset.sup_le fun i hi => hT i (Finset.mem_range.1 hi))

theorem box_inf_step_le_shifted_step {x : M.F} {R q : ℕ} (hx : is_bounded_integral_filtration x R) (hq : q ≠ 0) (m a : ℤ) :
    box_siegel_family_1 c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  have hq' : ((q : ℝ≥0)) ≠ 0 := by exact_mod_cast hq
  rw [is_bounded_integral_filtration.sum_step_eq_finset_sup hx (c.is_integral_of_jet_coordinates.smul q)]
  refine le_trans ?_ (le_iSup _ a)
  refine le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (le_of_eq ?_)))
  rw [Mri_100.smul_step_bounds hq']
  congr 1; push_cast; field_simp; ring

theorem trunc_apply_1 {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction_1 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [binary_map_apply_eq_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · simp [trunc, show (i : ℕ) ≠ j from fun e => hj (Fin.ext e.symm)]
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem HomogeneousMetricData.constant_section_step_bound {𝔟 : SaturatedSiegelFamilyData M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : arithmeticAction_1 M.W (symmetric_power_matrix g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : HomogeneousMetricData c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.matrix_action_value g c).1 := by
  by_cases hi : (i : ℕ) ≤ 2 * c.R
  · have hc : (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ) = (c.R : ℝ) - (i : ℕ) := by push_cast; ring
    have h_le_1973 : (fun _ => κ i) ∈ (c.z.step (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ)).1 := by
      rw [hc]; simpa using h i
    have hlead : (fun _ => κ i) ∈ ((𝔟.exists_glued_residue_data g (2 * c.R + 1) ⊓ deriv_eq_sum_of_weighted_sum fun i' : Fin (2 * c.R + 1) =>
        c.z.step (c.R - i' + if (i' : ℕ) < (i : ℕ) then 1 else 0)).map (exists_geometric_bound_of_generators K _ i)).1 := by
      refine ⟨arithmeticAction_1 M.W (trunc K (2 * c.R + 1) e) κ, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · exact (le_iSup (fun e' => ((𝔟.b e').exi_108 (symmetric_power_matrix g e')).map (trunc K (2 * c.R + 1) e')) e)
          ⟨κ, hκ, rfl⟩
      · refine (mem_coordinate_product_iff _ _).2 fun i' => ?_
        rw [trunc_apply_1]
        by_cases h' : (i' : ℕ) < e <;> simp only [h', ↓reduceDIte]
        exacts [h ⟨i', h'⟩, Submodule.zero_mem _]
      · funext u
        rw [binary_map_apply_eq_sum, Finset.sum_eq_single ⟨i, by omega⟩ (fun j _ hj => ?_) (by simp)]
        · simp [exists_geometric_bound_of_generators, trunc_apply_1]
        · simp [exists_geometric_bound_of_generators, show (j : ℕ) ≠ i from fun e => hj (Fin.ext e)]
    have hcell : (fun _ => π (κ i)) ∈ (𝔟.one_le_valuation_of_integral_ratios g c.z c.R i).1 := by
      rw [← sub_sub_cancel (fun _ : Unit => κ i) (fun _ => π (κ i))]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left hlead) (Submodule.mem_sup_right ?_)
      rw [← hc]; exact hπ.sub (κ i) h_le_1973
    have h_loc_8599 : (fun _ => π (κ i)) ∈ (c.z'.step (((i : ℕ) : ℝ) - c.R)).1 := by
      rw [← neg_sub, ← hc]
      exact (Submodule.mem_inf.1 (hπ.mem (κ i))).2
    exact (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j ⊓ c.z'.step (j - c.R))
      ⟨i, by omega⟩) (Submodule.mem_inf.2 ⟨hcell, h_loc_8599⟩)
  · have hm := hπ.mem (κ i)
    rw [box_eq_bot_of_lt c (m := c.R - i) (by omega)] at hm
    rw [(Submodule.mem_bot K).1 hm]; exact Submodule.zero_mem _

theorem sum_triangular_eq_weighted_sum_1 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

private theorem sum_reverse_range_eq_triangular (k : ℕ) : ∑ i ∈ Finset.range k, ((k : ℝ) - i) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), Finset.sum_add_distrib, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring

variable {x : M.F} {R : ℕ}

private theorem step_eq_top_below_neg_radius (hx : is_bounded_integral_filtration x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (hx.2.1 ▸ x.anti ha)

private theorem paired_integral_sum_bound (hx : is_bounded_integral_filtration x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, (N - i : ℝ) * eta_100 (x.step (R - i)) =
      (isi_100 x ^ 2 + (2 * (N - R) + 1) * x.mul_volume_ball_le_lintegral_of_circle_average + (N - R) * (N - R + 1) * M.paired_integrals_eq_diagonal) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htop : ∀ i : ℕ, eta_100 (x.step (R - (2 * R + i : ℕ))) = M.paired_integrals_eq_diagonal := fun i => by
    rw [step_eq_top_below_neg_radius hx (by push_cast; linarith), rank_top_eq_card]; simp
  have h_loc_21451 := hx.projection_coloring_eq
  have h_loc_6445 := hx.norm_sq_eq_step_sum
  set A := ∑ i ∈ Finset.range (2 * R), eta_100 (x.step (R - i))
  set B := ∑ i ∈ Finset.range (2 * R), (i : ℝ) * eta_100 (x.step (R - i))
  have h1 : ∑ i ∈ Finset.range (2 * R), (((2 * R + k : ℕ) : ℝ) - i) * eta_100 (x.step (R - i)) =
      (2 * R + k) * A - B := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h2 : ∑ i ∈ Finset.range (2 * R), (2 * ((R : ℝ) - i) - 1) * eta_100 (x.step (R - i)) =
      (2 * R - 1) * A - 2 * B := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i ∈ Finset.range k, (((2 * R + k : ℕ) : ℝ) - ((2 * R + i : ℕ) : ℝ)) *
      eta_100 (x.step (R - (2 * R + i : ℕ))) = k * (k + 1) / 2 * M.paired_integrals_eq_diagonal := by
    simp only [htop]
    rw [← Finset.sum_mul, ← sum_reverse_range_eq_triangular k]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [Finset.sum_range_add, h1, h3]
  push_cast
  linear_combination (-(2 * R + 2 * k + 1 : ℝ) / 2) * h_loc_21451 + (-1 / 2 : ℝ) * (h_loc_6445 + h2)

theorem bounded_filtration_square_formula (hx : is_bounded_integral_filtration x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, eta_100 (x.step (R - i)) = x.mul_volume_ball_le_lintegral_of_circle_average + (N - R) * M.paired_integrals_eq_diagonal ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * eta_100 (x.step (R - i)) =
      (isi_100 x ^ 2 + (2 * (N - R) + 1) * x.mul_volume_ball_le_lintegral_of_circle_average + (N - R) * (N - R + 1) * M.paired_integrals_eq_diagonal) / 2 := by
  refine ⟨?_, paired_integral_sum_bound hx hN⟩
  have h1 := paired_integral_sum_bound hx (N := N + 1) (by omega)
  have h0 := paired_integral_sum_bound hx hN
  have hN' : eta_100 (x.step (R - N)) = M.paired_integrals_eq_diagonal := by
    have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
    rw [step_eq_top_below_neg_radius hx (by linarith), rank_top_eq_card]; simp
  have hs := sum_triangular_eq_weighted_sum_1 (fun i => eta_100 (x.step (R - i))) (N + 1)
  rw [Finset.sum_range_succ (fun d => ∑ i ∈ Finset.range (d + 1), eta_100 (x.step (R - i))) N, sum_triangular_eq_weighted_sum_1,
    Finset.sum_range_succ (fun i => eta_100 (x.step (R - i))) N, hN'] at hs
  push_cast at h1 hs
  linarith

theorem triangular_sum_estimate (hx : is_bounded_integral_filtration x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), eta_100 (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.paired_integrals_eq_diagonal - (n + 1) * PrimeLocalAnalysis.exists_separating_dot_product x a + PrimeLocalAnalysis.sum_prod_dot_product x a := by
  obtain rfl : a = R - s := by linarith
  rw [sum_triangular_eq_weighted_sum_1 (fun i => eta_100 (x.step (R - s - i))) (n + 1)]
  have hb := paired_integral_sum_bound hx (N := s + (n + 1)) (by omega)
  rw [Finset.sum_range_add] at hb
  have ht : ∀ i ∈ Finset.range (n + 1),
      (((s + (n + 1) : ℕ) : ℝ) - ((s + i : ℕ) : ℝ)) * eta_100 (x.step (R - ((s + i : ℕ) : ℝ))) =
        (((n + 1 : ℕ) : ℝ) - i) * eta_100 (x.step (R - s - i)) := fun i _ => by
    push_cast; ring_nf
  rw [Finset.sum_congr rfl ht] at hb
  have hnn : 0 ≤ ∑ i ∈ Finset.range s, (((s + (n + 1) : ℕ) : ℝ) - i) * eta_100 (x.step (R - i)) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ENNReal.toReal_nonneg
    have : (i : ℝ) < s := by exact_mod_cast Finset.mem_range.1 hi
    push_cast; linarith
  rw [Nat.cast_choose_two, PrimeLocalAnalysis.exists_separating_dot_product, PrimeLocalAnalysis.sum_prod_dot_product]
  push_cast at hb hnn ⊢
  linear_combination hb + hnn

end ProjectiveResidueMatrices
end Ari_102.weighted_atlas_transform
