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

theorem bounded_lie_equations (m : ℤ) : ∃ π, HomogeneousMetricData c m π := by
  obtain ⟨π, idem, ske_100, sum, prime_degree_bounds_map_cast_int_matrix, up, -, keep⟩ := c.exists_orthogonal_filtration_projections
  have one_sub_idempotent : ∀ i w, (π i).1 ((π i).1 w) = (π i).1 w := fun i w =>
    LinearMap.congr_fun (congrArg Subtype.val (idem i)) w
  have h_ne_196 : ∀ i i', i ≠ i' → ∀ w, (π i).1 ((π i').1 w) = 0 := fun i i' h w =>
    LinearMap.congr_fun (congrArg Subtype.val (ske_100 i i' h)) w
  have mem : ∀ i w, (fun _ => (π i).1 w) ∈ (box_siegel_family_1 c i).1 := fun i w => (prime_degree_bounds_map_cast_int_matrix i).le ⟨fun _ => w, trivial, rfl⟩
  have kill : ∀ i n : ℤ, i < n → ∀ w, (fun _ => w) ∈ (c.z.step n).1 → (π i).1 w = 0 := fun i n h w hw => by
    have : c.z.step n ≤ transform_submodule (1 - π i) ⊤ := (up n).trans_le <| iSup₂_le fun i' hi' => by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨fun u => (π i').1 (x u), trivial, funext fun u => by simp [h_ne_196 i i' (by omega)]⟩
    obtain ⟨x, -, e⟩ := this hw
    rw [← congrFun e ()]
    simp [one_sub_idempotent]
  refine ⟨(π m).1, mem m, fun w hw => ?_, fun w hw => ?_, fun w hw => kill m (m + 1) (by omega) w ?_,
    fun S hS w hw => (keep S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨x, -, e⟩ := (prime_degree_bounds_map_cast_int_matrix m).ge hw
    rw [← congrFun e ()]
    exact one_sub_idempotent m _
  · have e : (fun _ : Unit => w - (π m).1 w) =
        ∑ i ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ : Unit => (π i).1 (w - (π m).1 w) := by
      funext u
      simpa using (LinearMap.congr_fun (congrArg Subtype.val sum) (w - (π m).1 w)).symm
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_trichotomy i m with h | rfl | h
    · rw [map_sub, kill i m h w hw, h_ne_196 i m h.ne, sub_zero]
      exact Submodule.zero_mem _
    · rw [map_sub, one_sub_idempotent, sub_self]
      exact Submodule.zero_mem _
    · exact c.z.anti (by exact_mod_cast h) (mem i _).1
  · exact_mod_cast hw

theorem step_inf_box_eq_bot (m : ℤ) : c.z.step (m + 1) ⊓ box_siegel_family_1 c m = ⊥ := by
  obtain ⟨π, hπ⟩ := bounded_lie_equations c m
  exact le_bot_iff.1 fun x hx => mem_bot_of_empty_variables.2 (funext fun _ => (hπ.fix _ hx.2).symm.trans (hπ.zero _ hx.1))

theorem box_eq_bot_of_lt {m : ℤ} (h : m < -c.R) : box_siegel_family_1 c m = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans ((c.z'.anti (by exact_mod_cast (by omega : (c.R : ℤ) + 1 ≤ -m))).trans
    c.is_integral_of_jet_coordinates.2.2.le))

theorem summed_ratio_bound {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ box_siegel_family_1 c (c.R - i)) : ∑ i ∈ Finset.range N, eta_100 (Y i) ≤ eta_100 T := by
  have h : ∀ n ≤ N, ∑ i ∈ Finset.range n, eta_100 (Y i) ≤ eta_100 (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) := by
    intro n hn
    induction n with
    | zero => simpa using subspace_measure_nonneg_1 _
    | succ n ih =>
      have h₁ := weight_sup_add_weight_inf (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) (Y n)
      have h₂ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊓ Y n = ⊥ :=
        le_bot_iff.1 ((inf_le_inf inf_le_right (hY n)).trans (step_inf_box_eq_bot c _).le)
      have h₃ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊔ Y n ≤ T ⊓ c.z.step ((c.R - (n + 1 : ℕ) : ℤ) + 1) :=
        sup_le (inf_le_inf_left _ (c.z.anti (by push_cast; linarith)))
          (le_inf (hT n hn) ((hY n).trans (inf_le_left.trans (c.z.anti (by push_cast; linarith)))))
      rw [h₂, bottom_weight_eq_zero] at h₁
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), ratio_multiplier_mono h₃]
  exact (h N le_rfl).trans (ratio_multiplier_mono inf_le_left)

theorem box_inf_step_le_shifted_step {x : M.F} {R q : ℕ} (hx : is_bounded_integral_filtration x R) (hq : q ≠ 0) (m a : ℤ) :
    box_siegel_family_1 c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  rw [hx.sum_step_eq_finset_sup (c.is_integral_of_jet_coordinates.smul q)]
  refine le_iSup_of_le a (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans ?_)))
  rw [Mri_100.smul_step_bounds (by exact_mod_cast hq)]
  refine c.z'.anti (le_of_eq ?_)
  push_cast
  field_simp
  ring

theorem trunc_apply_1 {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction_1 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [binary_map_apply_eq_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => by simp [trunc, Fin.ext_iff.not.1 hj.symm]) (by simp)]
    simp [trunc]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right (by omega), zero_smul]

theorem HomogeneousMetricData.constant_section_step_bound {𝔟 : SaturatedSiegelFamilyData M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : arithmeticAction_1 M.W (symmetric_power_matrix g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : HomogeneousMetricData c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.matrix_action_value g c).1 := by
  rcases lt_or_ge (2 * c.R) i with hi | hi
  · exact bot_le (a := 𝔟.matrix_action_value g c) ((box_eq_bot_of_lt c (by omega)).le (hπ.mem _))
  have hcell : (fun _ => κ i) ∈ (𝔟.one_le_valuation_of_integral_ratios g c.z c.R i).1 := by
    refine le_sup_left (b := c.z.step (c.R - i + 1)) (a := int_102.Sub.map _ _) ⟨arithmeticAction_1 M.W (trunc K _ e) κ, ⟨?_, ?_⟩, ?_⟩
    · exact le_iSup (fun e => (((𝔟.b e).exi_108 (symmetric_power_matrix g e)).map (trunc K (2 * c.R + 1) e) : M.Sub _)) e ⟨κ, hκ, rfl⟩
    · refine (mem_coordinate_product_iff _ _).2 fun i' => ?_
      rw [trunc_apply_1]
      by_cases h₁ : (i' : ℕ) < e
      · rw [dite_eq_left h₁]
        exact h ⟨i', h₁⟩
      · rw [dite_eq_right h₁]
        exact Submodule.zero_mem _
    · funext _
      rw [binary_map_apply_eq_sum, Finset.sum_eq_single ⟨i, by omega⟩
        (fun j _ hj => by rw [exists_geometric_bound_of_generators, ite_eq_right fun h => hj (Fin.ext h), zero_smul]) (by simp)]
      simp [exists_geometric_bound_of_generators, trunc_apply_1]
  rw [← SaturatedSiegelFamilyData.transition_sup_eq hg 𝔟 c i hi] at hcell
  obtain ⟨y, hy, y', hy', e⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 hcell
  rw [← congrFun e (), Pi.add_apply, map_add, hπ.zero (y' ()) (by simpa using hy'), add_zero]
  exact hπ.keep _ (SaturatedSiegelFamilyData.matrix_action_filtration_compatible hg 𝔟 c) _ hy.1

theorem sum_triangular_eq_weighted_sum_1 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

variable {x : M.F} {R : ℕ}

theorem bounded_filtration_square_formula (hx : is_bounded_integral_filtration x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, eta_100 (x.step (R - i)) = x.mul_volume_ball_le_lintegral_of_circle_average + (N - R) * M.paired_integrals_eq_diagonal ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * eta_100 (x.step (R - i)) =
      (isi_100 x ^ 2 + (2 * (N - R) + 1) * x.mul_volume_ball_le_lintegral_of_circle_average + (N - R) * (N - R + 1) * M.paired_integrals_eq_diagonal) / 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h₁ := hx.projection_coloring_eq
    have h₂ := hx.norm_sq_eq_step_sum
    have e : ∑ i ∈ Finset.range (2 * R), ((2 * R : ℕ) - i : ℝ) * eta_100 (x.step (R - i)) =
        (∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * eta_100 (x.step (R - i)) +
          (2 * R + 1) * ∑ i ∈ Finset.range (2 * R), eta_100 (x.step (R - i))) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, ← h₁, h₂]
    push_cast
    constructor <;> ring
  | succ N hN ih =>
    have top : eta_100 (x.step (R - N)) = M.paired_integrals_eq_diagonal := by
      have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
      rw [top_unique (hx.2.1.ge.trans (x.anti (by linarith)))]
      rfl
    rw [← sum_triangular_eq_weighted_sum_1] at ih ⊢
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, ih.1, ih.2, top]
    push_cast
    constructor <;> ring

theorem triangular_sum_estimate (hx : is_bounded_integral_filtration x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), eta_100 (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.paired_integrals_eq_diagonal - (n + 1) * PrimeLocalAnalysis.exists_separating_dot_product x a + PrimeLocalAnalysis.sum_prod_dot_product x a := by
  have h := (bounded_filtration_square_formula hx (N := s + (n + 1)) (by omega)).2
  have h₀ : 0 ≤ ∑ i ∈ Finset.range s, ((s + (n + 1) : ℕ) - i : ℝ) * eta_100 (x.step (R - i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg
      (sub_nonneg.2 (by have := Finset.mem_range.1 hi; exact_mod_cast (by omega))) (subspace_measure_nonneg_1 _)
  have e : ∑ i ∈ Finset.range (n + 1), ((s + (n + 1) : ℕ) - (s + i : ℕ) : ℝ) * eta_100 (x.step (R - (s + i : ℕ))) =
      ∑ i ∈ Finset.range (n + 1), ((n + 1 : ℕ) - i : ℝ) * eta_100 (x.step (a - i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (R - (s + i : ℕ) : ℝ) = a - i by push_cast; linarith]
      push_cast
      ring
  rw [Finset.sum_range_add, e, ← ha] at h
  rw [← ha] at h₀
  rw [sum_triangular_eq_weighted_sum_1, Nat.cast_choose_two, PrimeLocalAnalysis.exists_separating_dot_product, PrimeLocalAnalysis.sum_prod_dot_product]
  push_cast at h h₀ ⊢
  linarith

end ProjectiveResidueMatrices
end Ari_102.weighted_atlas_transform
