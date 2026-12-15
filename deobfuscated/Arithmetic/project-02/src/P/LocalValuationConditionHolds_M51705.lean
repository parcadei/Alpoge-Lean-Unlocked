module
public import P.PointValZero_M79248
public import P.BoundFactorialGrowthMono_M45925

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace local_valuation_condition_7
open w_arith.MonotoneChainCompleteness.local_valuation_condition_7

section Sum
variable {F : Type} [Field F] [NumberField F]

open Classical in
def theta_lattice_summand {ι : Type} (κ : ι → F) (φ : F) (c : Place_1 F → ι) (T : Finset (Place_1 F)) (x : T → ℝ) (R : ℕ+)
    (w : Place_1 F) : ℝ :=
  place_contribution κ φ c T (fun _ => 1) R w + if hw : w ∈ T then x ⟨w, hw⟩ else 0

theorem theta_summand_finite_support_and_sum (hPL : AbsoluteValueExtensionLaws) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F) (hφ : φ ≠ 0)
    (c : Place_1 F → ι) (T : Finset (Place_1 F)) (x : T → ℝ) (R : ℕ+) :
    (theta_lattice_summand κ φ c T x R).support.Finite ∧ ∑ᶠ w, theta_lattice_summand κ φ c T x R w =
      (∑ᶠ w : Place_1 F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (x w - w.1.log_residue_norm) -
        2 * finrank ℚ F * Real.log (R : ℕ) := by
  classical
  obtain ⟨hfin, hsum⟩ := place_contribution_finite_sum hPL κ hκ φ hφ c T (fun _ => 1) (fun _ => one_ne_zero) R
  set X : Place_1 F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have h_loc_14194 : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have h_loc_16121 : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (h_loc_14194 w (Finset.mem_coe.not.mp hT))
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (h_loc_14194 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  have heq : theta_lattice_summand κ φ c T x R = fun w => place_contribution κ φ c T (fun _ => 1) R w + X w := by
    funext w
    simp only [theta_lattice_summand, hX]
  refine ⟨heq ▸ (hfin.union h_loc_16121).subset (Function.support_add _ _), ?_⟩
  rw [heq, finsum_add_distrib hfin h_loc_16121, hsum, hXs]
  simp only [place_norm_one_3 hPL, Real.log_one, neg_zero, zero_sub, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

end Sum

private theorem sub_linear_error_le {A C L L' J B B' c N : ℝ} (h : A - C * L + L' ≤ J + B) (hc : c ≤ N)
    (hB : 0 ≤ B') : A - N - B + (-C * L + L') ≤ J - c + B' := by
  linarith

private theorem sub_error_le {X J B B' c : ℝ} (h : X ≤ J - c + B) (hB : 0 ≤ B') :
    X - 0 - B + 0 ≤ J - c + B' := by
  linarith

private theorem add_le_of_error_bound {S A B C Y E₀ D RingExtensionWithParameters : ℝ} (hS : S = A + B - C) (h_loc_6240 : S ≤ Y + (E₀ + D))
    (hE : E₀ + (D + C) ≤ RingExtensionWithParameters) : A + B ≤ Y + RingExtensionWithParameters := by
  linarith

theorem valuation_bound_of_vojta (hPL : AbsoluteValueExtensionLaws) (h_loc_16078 : adapted_derivation_basis) (h_loc_5254 : number_field_valuation_approximation)
    (hFE : number_field_extension_condition_11) (hCF : local_valuation_condition_3) (h_loc_13446 : local_number_field_criterion) {G : ℕ → ℕ} (hG : Num_100 G)
    (hS : Pol_100.EquivariantRadialContraction G) (h_loc_7162 : FieldTuple G) (hBC : vojta_conjecture G) (h_loc_6093 : local_jacobian_norm_lower_bound G)
    (h_loc_18499 : number_field_valuation_condition_104 G) (h_le_2196 : germ_log_height_sum_bound G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (h_mem_2241 : valuation_error_condition_1 e err)
    {E : ℕ → ℕ → ℕ} {ApproximateDerivation : ℕ → ℕ → ℝ → ℝ} (hE : ∀ g d, G (iterated_genus_bound G e g d) ≤ E g d)
    (h_le_6141 : ∀ g d (L : ℝ), 0 ≤ L → err (growth_index_1 G g) d L +
      (d * G (triple_iterate_succ G g) + 2 * d * Real.log (G (triple_iterate_succ G g)).factorial) ≤ ApproximateDerivation g d L) :
    uniform_error_condition E ApproximateDerivation := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  have hlo_168 := prime_power_window_bounds_1 hG
  obtain ⟨h1, h_arg_12719, hpos, h_le_5651, hab, intertwine_transformed_operator, h_arg_14712⟩ := degree_cost_le_iterate hG e g (finrank ℚ F)
  have h_ne_zero_105 := hlo_168 (iterated_genus_bound G e g (finrank ℚ F))
  have h_le_943 := hE g (finrank ℚ F)
  have continuous_matrix_eq := hlo_168 (triple_iterate_succ G g)
  have hgg := hlo_168 g
  have h_loc_21873 : G g ≤ triple_iterate_succ G g :=
    (hG.1 (Nat.le_of_succ_le hgg)).trans ((hG.1 (hG.1 (Nat.le_of_succ_le hgg))).trans h_arg_12719)
  have hqs : q + s ≤ g := h𝒜.1
  have hU : ∀ i, ∃ x, x ∈ (𝒜.U i).1 := fun i => ⟨P.pt, hP i⟩
  obtain ⟨z, h_loc_3506, hgen⟩ := h_loc_7162 k V q s 𝒜 F P (hP 0)
  rcases hgen (iterated_genus_bound G e g (finrank ℚ F)) (polynomial_size_bounds_mono_2 (by omega) h𝒜) with hx | hz
  · exact Or.inl (exceptional_mono_1 h_le_943 hx)
  have h_mem_2380 : ∀ b ≤ iterated_genus_bound G e g (finrank ℚ F), point_complexity_bound b 𝒜.τ z := fun b hb =>
    point_complexity_bound_antitone hb hz
  rcases hBC g k V q s 𝒜 h𝒜 F P hP with hx | h_loc_2824
  · exact Or.inl (exceptional_mono_1 (by omega) hx)
  obtain ⟨aev_100, has_deriv_at_radial_eval⟩ := (h_loc_16078 k V 𝒜.τ 𝒜.independent).2
  have hxc := derivation_basis_coordinates_comp 𝒜 aev_100
  have h_cont_140 : ∀ b f, Alg_102 b 𝒜.τ f → Alg_102 b ((pair_of_derivation_basis_1 𝒜 aev_100).x ∘ reconstruction_index 𝒜) f := by
    intro b f hf
    rw [hxc]
    exact hf
  have hxg : ∀ b, point_complexity_bound b 𝒜.τ z → point_complexity_bound b ((pair_of_derivation_basis_1 𝒜 aev_100).x ∘ reconstruction_index 𝒜) z := by
    intro b hb
    rw [hxc]
    exact hb
  have hcomp : z.val ∘ (pair_of_derivation_basis_1 𝒜 aev_100).x ∘ reconstruction_index 𝒜 = P.value_1 ∘ 𝒜.τ := by
    funext i
    rw [← h_loc_3506]
    exact congrArg z.val (congrFun hxc i)
  have hxe : ∀ b, Exceptional_1 b (z.val ∘ (pair_of_derivation_basis_1 𝒜 aev_100).x ∘ reconstruction_index 𝒜) →
      Exceptional_1 b (P.value_1 ∘ 𝒜.τ) := by
    intro b hb
    rw [hcomp] at hb
    exact hb
  rcases h_le_2196 (triple_iterate_succ G g) (pair_of_derivation_basis_1 𝒜 aev_100) (reconstruction_index 𝒜) (q + 1) s m 𝒜.t a σ
      (polynomial_reconstruction_bound h𝒜 h1 aev_100) (by omega) hA.1 (by omega)
      (fun i j => h_cont_140 _ _ <| alg_111 (by omega) (h𝒜.2 i j))
      (fun i => ⟨regular_nonzero_of_nonempty (hU i) (ha i).1,
        h_cont_140 _ _ <| alg_111 (by omega) (ha i).2⟩)
      (fun l => h_cont_140 _ _ <| alg_111 (by omega) (hσ l)) hA.2.1
      (algebraic_independent_coordinate_ratios_1 hA)
      (fun i O hO l => valuation_of_tuple_coordinate hA 𝒜 (ha i).1 O hO l) F z
      (hxg _ (h_mem_2380 _ h_arg_14712)) with hx | h_le_2133
  · exact Or.inl (exceptional_mono_1 (by omega) (hxe _ hx))
  rcases h_mem_2241 (growth_index_1 G g) (pair_of_derivation_basis_1 𝒜 aev_100) (reconstruction_index 𝒜)
      (polynomial_reconstruction_bound h𝒜 (by omega) aev_100) (derivation_index_admissible 𝒜 aev_100 has_deriv_at_radial_eval) F z
      (hxg _ (h_mem_2380 _ intertwine_transformed_operator))
      with hx | hsum
  · exact Or.inl (exceptional_mono_1 (by omega) (hxe _ hx))
  right
  intro c T Y W weierstrass_coordinate_data h j hc hD
  rw [← h_loc_3506]
  have hb : ∀ (w : Place_1 F) j, w.norm (z.val (𝒜.t (c w) j)) ≤
      w.bound (counting_profile_condition_factorial (triple_iterate_succ G g)) := by
    intro w j
    rw [h_loc_3506]
    exact (h_loc_2824 w (c w) (hc w) j).trans (bound_factorial_growth_mono hPL w h_loc_21873)
  have h_loc_9730 : point_complexity_bound (G g) 𝒜.τ z := h_mem_2380 _ (by omega)
  have h_loc_8506 : ∀ i, z.val (κ i) ≠ 0 := fun i =>
    (specialization_bound_of_alg_size hG hS 𝒜.independent h_loc_9730 (hκ i).2 (regular_nonzero_of_nonempty (hU i) (hκ i).1)).2.2.2
  have h_le_170 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_loc_21117 : z.val φ ≠ 0 := (specialization_bound_of_alg_size hG hS 𝒜.independent h_loc_9730 hφ h_le_170).2.2.2
  set x : T → ℝ := fun w => -(weierstrass_coordinate_data w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) with h_arg_1444
  obtain ⟨hfin, h_loc_16559⟩ := theta_summand_finite_support_and_sum hPL (fun i => z.val (κ i)) h_loc_8506 (z.val φ) h_loc_21117 c T x
    (counting_profile_condition_factorial (G (triple_iterate_succ G g)))
  have h_loc_23921 := hPL F
  have hle_124 : ∀ (w : Place_1 F) N, 0 ≤ Real.log (w.bound N) := fun w N =>
    Real.log_nonneg (h_loc_23921.2.1 w N 1).1
  have h_loc_11709 : ∀ (w : Place_1 F) {ι : Type} (u : ι → F), local_height_1 w u ≤ w.log_residue_norm := by
    intro w ι u
    unfold local_height_1
    split
    · exact le_rfl
    · exact (h_loc_23921.2.1 w 1 1).2.2.1
  have key := hsum (theta_lattice_summand (fun i => z.val (κ i)) (z.val φ) c T x (counting_profile_condition_factorial (G (triple_iterate_succ G g)))) hfin
    (fun w => by
      by_cases hw : w ∈ T
      · have h_le_1648 := hD ⟨w, hw⟩
        obtain ⟨u, hu, blo_104, hle⟩ := derivation_basis_size_bound_1 hPL h_loc_13446 hG hS h_loc_6093 𝒜 h𝒜 aev_100 has_deriv_at_radial_eval hK hφ (hκ (c w))
          (hU (c w)) h_le_1648.1 h_le_1648.2.1 h_le_1648.2.2.1 h_le_1648.2.2.2.1 h_le_1648.2.2.2.2 z (h_mem_2380 _ h_arg_14712) w (hb w)
        refine ⟨u, fun i => h_cont_140 _ _ <| alg_111 (by omega) (hu i), blo_104, ?_⟩
        simp only [theta_lattice_summand, place_contribution, hw, ↓reduceDIte, ↓reduceIte, mul_one, h_arg_1444]
        exact sub_linear_error_le hle (h_loc_11709 w _) (hle_124 w _)
      · obtain ⟨u, hu, blo_104, hle⟩ := derivation_basis_size_bound h_loc_5254 hFE hCF hG hS h_loc_18499 𝒜 h𝒜 aev_100 has_deriv_at_radial_eval hK hφ
          (hκ (c w)) (hU (c w)) z (h_mem_2380 _ h_arg_14712) w (hb w)
        refine ⟨u, fun i => h_cont_140 _ _ <| alg_111 (by omega) (hu i), blo_104, ?_⟩
        simp only [theta_lattice_summand, place_contribution, hw, ↓reduceDIte, ↓reduceIte, mul_one]
        exact sub_error_le hle (hle_124 w _))
  have h_ne_zero_173 : 0 ≤ logHeight (z.val ∘ (pair_of_derivation_basis_1 𝒜 aev_100).x) := by
    refine w_arith.MonotoneChainCompleteness.local_valuation_condition_7.log_height_nonneg_of_coord_one hPL _ 0 ?_
    change z.val ((pair_of_derivation_basis_1 𝒜 aev_100).x 0) = 1
    rw [(pair_of_derivation_basis_1 𝒜 aev_100).x_zero]
    simp only [w_arith.V.FieldValuedPoint.val]
    split
    · exact map_one z.φ
    · exact absurd (one_mem _) ‹_›
  have h_loc_16987 := height_estimate_of_affine_bound h_ne_zero_173 hpos hab (h_le_2133 c hb) key
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h_loc_11969 := h_le_6141 g (finrank ℚ F) _ hL
  have hR : (((counting_profile_condition_factorial (G (triple_iterate_succ G g)) : ℕ+) : ℕ) : ℝ) = ((G (triple_iterate_succ G g)).factorial : ℝ) :=
    rfl
  rw [hR] at h_loc_16559
  exact add_le_of_error_bound h_loc_16559 h_loc_16987 h_loc_11969

end local_valuation_condition_7

theorem local_valuation_condition_holds_4 : local_valuation_condition_7 := by
  intro hPL h_loc_16078 h_loc_5254 hFE hCF h_loc_13446 G G' hL hS h_loc_7162 hBC h_loc_6093 h_loc_18499 h_le_2196
  exact ⟨fun h_mem_2241 => local_valuation_condition_7.valuation_bound_of_vojta hPL h_loc_16078 h_loc_5254 hFE hCF h_loc_13446 hL.1 hS h_loc_7162 hBC h_loc_6093 h_loc_18499 h_le_2196
      h_mem_2241 (fun g d => (w_arith.MonotoneChainCompleteness.local_valuation_condition_7.iterate_growth_bounds_1 hL g d).1)
      (fun g d L h_lt_325 => (w_arith.MonotoneChainCompleteness.local_valuation_condition_7.iterate_growth_bounds_1 hL g d).2 L h_lt_325),
    fun h_mem_2241 => local_valuation_condition_7.valuation_bound_of_vojta hPL h_loc_16078 h_loc_5254 hFE hCF h_loc_13446 hL.1 hS h_loc_7162 hBC h_loc_6093 h_loc_18499 h_le_2196
      h_mem_2241 (fun g d => (w_arith.MonotoneChainCompleteness.local_valuation_condition_7.log_factorial_growth_bound hL g d).1)
      (fun g d L h_lt_325 => (w_arith.MonotoneChainCompleteness.local_valuation_condition_7.log_factorial_growth_bound hL g d).2 L h_lt_325)⟩

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
