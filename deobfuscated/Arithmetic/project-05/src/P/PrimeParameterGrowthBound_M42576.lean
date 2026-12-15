module
public import P.IntegralDifferentialBasis_M66931
public import P.SumSmulDerivationApply_M67277
public import P.ProjectiveHeightFormulaAndNonneg_M27166
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (pair_with_derivation_basis exists_derivation_basis_jacobian jacobian_scaling_height exceptional_mono_1 alg_111
  pair_bound_mono val_eq_hom_of_mem residue_congr_mul specialize_mv_polynomial log_height_le_of_proportional log_abs_number_field_discr_nonneg_1)

private theorem height_pair_change_basis {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (h_loc_2086 : ∀ u : Fin P.n → P.K, P.der_117 u = (pair_with_derivation_basis P b).der_117 u * δ)
    (h : height_pair_condition P m k f) : height_pair_condition (pair_with_derivation_basis P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have blo_104 := h_loc_2086 u
  refine ⟨u, fun h0 => hu (by rw [blo_104]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (pair_with_derivation_basis P b).der_117 u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (pair_with_derivation_basis P b).der_117 u ^ m) = f / (P.x c ^ k * P.der_117 u ^ m) := by
    rw [blo_104]
    ring
  rw [e]
  exact hmem

private theorem prime_parameter_growth_bound {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_2020 : Pol_100.EquivariantRadialContraction G) (h_loc_14536 : finite_support_log_norm_sum_bound G)
    (hGE : exceptional_or_bounded_point_lift G) (hHG : exceptional_or_specialization_height_bound G) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ)
    (h_mem_2241 : valuation_error_condition_1 e err) (he : ∀ g d, G g ≤ e g d) (hlo_101 : ∀ g d L, 0 ≤ L → 0 ≤ err g d L)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hB : height_pair_condition_1 g P T m k f)
    (hF : ∀ i, height_pair_condition P m k (f i)) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises_1 P.x y) :
    Exceptional_1 (G (e (G g) (finrank ℚ F) + G g)) (y ∘ T) ∨ Exceptional_1 (e (G g) (finrank ℚ F)) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + G g) := by
  classical
  have h_loc_24806 := hB.1
  have hg : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  by_cases hf : f = 0
  · right; right
    have house_zero_2 : (fun i => aeval y (p i)) = 0 := funext fun i =>
      hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [house_zero_2, logHeight_zero, zero_div]
    have h1 := (AffineRatioCover.projective_height_formula_and_nonneg P F y).2.1
    have h2 := logHeight_nonneg y
    have h3 := hlo_101 (G g) (finrank ℚ F) _ (log_abs_number_field_discr_nonneg_1 F)
    have h4 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ 1 / (g + 1) := by positivity
    have abv_100 : (0 : ℝ) ≤ k + 1 / (g + 1) := by positivity
    have h7 : (0 : ℝ) ≤ m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h3) h4
    have h_loc_9582 : (0 : ℝ) ≤ m * P.projective_height_1 y := mul_nonneg (Nat.cast_nonneg _) h1
    have h_loc_102 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := mul_nonneg abv_100 (div_nonneg h2 h4)
    have hlo_156 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    linarith
  obtain ⟨b, δ, hδ, hD, h_loc_2086⟩ := exists_derivation_basis_jacobian P T h_loc_24806
  have hB' : height_pair_condition_1 g (pair_with_derivation_basis P b) T m k fun i => f i / δ ^ m := jacobian_scaling_height h_loc_2086 hB
  have hF' : ∀ i, height_pair_condition (pair_with_derivation_basis P b) m k (f i / δ ^ m) := fun i => height_pair_change_basis h_loc_2086 (hF i)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  set d := finrank ℚ F
  have hle : G g ≤ e (G g) d + G g := Nat.le_add_left _ _
  rcases hGE (e (G g) d + G g) P T (pair_bound_mono (hg.trans hle) h_loc_24806) F y hy with hE | ⟨z, hz, hzy⟩
  · exact Or.inl hE
  rcases hHG e err h_mem_2241 g (pair_with_derivation_basis P b) T m k N _ hB' hD hF' hf' F z hz with hE | hH
  · refine Or.inr (Or.inl ?_)
    have hc : z.val ∘ P.x ∘ T = y ∘ T := by rw [← hzy]; rfl
    exact hc ▸ hE
  right; right
  change logHeight (z.val ∘ fun i => f i / δ ^ m) / d ≤ m * P.projective_height_1 (z.val ∘ P.x) +
    (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / d) + _ at hH
  rw [hzy] at hH
  refine le_trans ?_ hH
  have hA := (h_loc_14536 g (pair_with_derivation_basis P b) T m k N _ hB' hD).1
  have hmem : ∀ i, f i / δ ^ m ∈ z.A := fun i => hz _ (alg_111 hle (hA i))
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_loc_24806.2.1 }
  have hinv : (f i₀ / δ ^ m)⁻¹ ∈ z.A :=
    hz _ (alg_111 ((he (G g) d).trans (Nat.le_add_right _ _)) ((h_loc_2020.1 E (G g) _ _ (hA i₀) (hA i₀)).2.2.2.1))
  have h_loc_14555 : z.val 1 = 1 := by rw [val_eq_hom_of_mem z z.A.one_mem]; exact map_one z.φ
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := residue_congr_mul z (hmem i₀) hinv
    rw [mul_inv_cancel₀ hf₀, h_loc_14555] at h1
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact one_ne_zero h1
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz _ (alg_111 (hg.trans hle) (h_loc_24806.2.2.1 c))
  have com_102 : (fun c => z.val (P.x c)) = y := hzy
  have hp : logHeight (fun i => aeval y (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine log_height_le_of_proportional hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := specialize_mv_polynomial z P.x hxA (p i)
    have hj := specialize_mv_polynomial z P.x hxA (p j)
    rw [com_102] at hi hj
    simp only [Function.comp_apply]
    rw [← hi.2, ← hj.2, ← residue_congr_mul z hi.1 (hmem j), ← residue_congr_mul z hj.1 (hmem i), hK]
  exact div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)

private theorem exists_iterated_exponential_bound {G G' : ℕ → ℕ} (hL : Lift G G') (g d : ℕ) :
    g * G (G g + d) + G g ≤ G' (g + d) ∧ G (G (G g + d) + G g) ≤ G' (g + d) ∧ G (G g + d) ≤ G' (g + d) ∧
      G (G (G g) + G g) ≤ G' g ∧ G (G g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[0] (g + d) := Nat.le_add_right g d
  have hd : d ≤ G^[0] (g + d) := Nat.le_add_left d g
  have h1 : G g ≤ G^[0 + 1] (g + d) := hG.apply_le_iterate_succ h0
  have h2 : G g + d ≤ G^[0 + 1 + 1] (g + d) := hG.lev_100 h1 (hG.up hd (by norm_num))
  have h3 : G (G g + d) ≤ G^[0 + 1 + 1 + 1] (g + d) := hG.apply_le_iterate_succ h2
  have h4 : g * G (G g + d) ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.mat_101 (hG.up h0 (by norm_num)) h3
  have h5 : G (G g + d) + G g ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.lev_100 h3 (hG.up h1 (by norm_num))
  have com_109 : g ≤ G^[0] g := le_rfl
  have shifted_commutator_sandwich_eq_zero : G g ≤ G^[0 + 1] g := hG.apply_le_iterate_succ com_109
  have mul_106 : G (G g) ≤ G^[0 + 1 + 1] g := hG.apply_le_iterate_succ shifted_commutator_sandwich_eq_zero
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : G (G g) + G g ≤ G^[0 + 1 + 1 + 1] g := hG.lev_100 mul_106 (hG.up shifted_commutator_sandwich_eq_zero (by norm_num))
  exact ⟨hL.le (hG.lev_100 h4 (hG.up h1 (by norm_num))) (by norm_num), hL.le (hG.apply_le_iterate_succ h5) (by norm_num),
    hL.le h3 (by norm_num), hL.le (hG.apply_le_iterate_succ ad_mul_vec_eq_inclusion_mul_ad_mul_projection) (by norm_num), hL.le mul_106 (by norm_num)⟩

theorem integral_submodule_number_field_valuation : w_arith.polynomial_submodule_integrality_condition.lifted_basis_number_field_valuation_condition := by
  intro G G' hL h_loc_2020 h_loc_14536 hGE hHG
  have hG := hL.1
  refine ⟨fun h_mem_2241 => ?_, fun h_mem_2241 => ?_⟩
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have exists_homogeneous_specialization : m ≤ g := by have := hB.2.1; omega
    have hlo_102 := exists_iterated_exponential_bound hL g (finrank ℚ F)
    rcases prime_parameter_growth_bound hG h_loc_2020 h_loc_14536 hGE hHG _ _ h_mem_2241 (fun _ _ => le_rfl)
        (fun _ _ _ h => mul_nonneg (Nat.cast_nonneg _) (by linarith)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (exceptional_mono_1 hlo_102.2.2.2.1 hE)
    · exact Or.inl (exceptional_mono_1 hlo_102.2.2.2.2 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have h_lt_325 := log_abs_number_field_discr_nonneg_1 F
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast exists_homogeneous_specialization
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast hlo_102.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set A : ℝ := 1 + Real.log |(discr F : ℝ)|
      have hA : 1 ≤ A := by simp only [A]; linarith
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have s1 : m * (X * A) / finrank ℚ F ≤ m * (X * A) := div_le_self (by positivity) hd
      have s2 : m * (X * A) ≤ g * (X * A) := mul_le_mul_of_nonneg_right hm (by positivity)
      have mul_vec_eq_zero_of_det_ne_zero : (G g : ℝ) ≤ G g * A := le_mul_of_one_le_right (Nat.cast_nonneg _) hA
      have determinant_product_equations_of_pos : ((g : ℝ) * X + G g) * A ≤ G' (g + finrank ℚ F) * A := mul_le_mul_of_nonneg_right hk (by linarith)
      nlinarith
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have exists_homogeneous_specialization : m ≤ g := by have := hB.2.1; omega
    have hlo_102 := exists_iterated_exponential_bound hL g (finrank ℚ F)
    rcases prime_parameter_growth_bound hG h_loc_2020 h_loc_14536 hGE hHG _ _ h_mem_2241 (fun g' d => hG.1 (Nat.le_add_right g' d))
        (fun _ _ _ h => add_nonneg h (Nat.cast_nonneg _)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (exceptional_mono_1 hlo_102.2.1 hE)
    · exact Or.inl (exceptional_mono_1 hlo_102.2.2.1 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast exists_homogeneous_specialization
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast hlo_102.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set L : ℝ := Real.log |(discr F : ℝ)|
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have e1 : m * (L + X) / finrank ℚ F = m * (L / finrank ℚ F) + m * X / finrank ℚ F := by ring
      have s1 : m * X / finrank ℚ F ≤ m * X := div_le_self (by positivity) hd
      have s2 : m * X ≤ g * X := mul_le_mul_of_nonneg_right hm hX
      linarith

end w_arith.polynomial_submodule_integrality_condition
