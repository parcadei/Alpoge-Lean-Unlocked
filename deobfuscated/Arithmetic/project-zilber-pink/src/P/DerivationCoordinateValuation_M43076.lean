import P.EvalEqZeroOfAevalEqZeroOfIndep_M00985

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicIntertwinerCompatibility.X
open Matrix Filter Topology
theorem derivation_coordinate_valuation {A : Type} [NormedCommRing A] {κ κ' : Type} [Finite κ] [Finite κ'] (M : Matrix κ' κ A) : ∃ c : ℝ, 1 ≤ c ∧ NormalizedWeightCoordinates c M := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun i : κ' × κ => ‖M i.1 i.2‖).bddAbove
  exact ⟨max 1 c, le_max_left _ _, fun i j => (hc ⟨(i, j), rfl⟩).trans (le_max_right _ _)⟩
variable {p : ℕ} [hp : Fact p.Prime] {S : LocalMatrixApproximation p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ}
theorem deep (T : S.PadicIsometricAction ζ A) {N : Subgroup S.G} (hN : N ∈ S.𝒪) {ε : ℝ} (e : 0 < ε) : ∃ g ∈ N, S.χ g ≠ 1 ∧ 0 < ‖S.z g‖ ∧ ‖S.z g‖ ≤ ε := by
  obtain ⟨η, h0, h⟩ := (T.exists_spanning_field_generators N hN).2.2.2
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (lt_min (lt_min e h0) one_pos) (strict_antitone_on_indices (p := p))
  have n : ‖(p : ℤ_[p]) ^ i‖ = (p : ℝ)⁻¹ ^ i := by rw [norm_pow, PadicInt.norm_p]
  let u : ℤ_[p]ˣ := Units.oneSub ((p : ℤ_[p]) ^ i) (n ▸ hi.trans_le (min_le_right _ _))
  have nu : ‖u.1 - 1‖ = (p : ℝ)⁻¹ ^ i := by rw [← n]; simp [u]
  obtain ⟨g, hg, a⟩ := h u (nu ▸ (hi.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le)
  have nz : ‖S.z g‖ = (p : ℝ)⁻¹ ^ i := by rw [← nu, LocalMatrixApproximation.z, a, PadicInt.norm_def]; simp
  have := pow_pos (quadratic_form_pos (p := p)) i
  refine ⟨g, hg, fun b => ?_, nz ▸ this, nz ▸ (hi.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le⟩
  rw [← nz, LocalMatrixApproximation.z, b] at this; simp at this
theorem exists_bounded_inverse_basis {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : S.G → Matrix κ κ ℚ_[p]} {Θ : Matrix κ κ S.Λ} (h : S.PadicIntertwinerCompatibility ρ Θ) :
    ∃ (B B' : Matrix κ κ S.Λ) (U : S.G → Matrix κ κ S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, 1 ≤ C ∧ B * B' = 1 ∧ B' * B = 1 ∧ ∀ g ∈ N,
      S.up (ρ g) * B.map (S.a g) = B * U g ∧ (∀ k ∈ N, (U g).map (S.a k) = U g) ∧ NormalizedWeightCoordinates (C * ‖S.z g‖) (U g - 1) ∧
      NormalizedWeightCoordinates (C * ‖S.z g‖ ^ 2) (B * U g * B' - 1 - S.z g • Θ) := by
  obtain ⟨B, B', C, N, hN, e, hB⟩ := h
  have e' := mul_eq_one_comm.1 e
  obtain ⟨a, a1, ha⟩ := derivation_coordinate_valuation B
  obtain ⟨b, evr_100, hb⟩ := derivation_coordinate_valuation B'
  obtain ⟨c, c1, hc⟩ := derivation_coordinate_valuation Θ
  have m1 : 1 ≤ max C c := c1.trans (le_max_right _ _)
  have dot_product_singleton_words : max C c ≤ b * max C c * a := by
    calc _ = 1 * max C c * 1 := by ring
      _ ≤ _ := by gcongr
  refine ⟨B, B', fun g => B' * S.up (ρ g) * B.map (S.a g), b * max C c * a, N, hN, m1.trans dot_product_singleton_words, e, e', fun g hg => ?_⟩
  have x : S.up (ρ g) * B.map (S.a g) = B * (B' * S.up (ρ g) * B.map (S.a g)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.one_mul]
  have z0 := norm_nonneg (S.z g)
  have map_zeta_ratio_inv_action := (norm_add_one_and_norm_le_one S g).2
  have y := mono (hB g hg).2 (mul_le_mul_of_nonneg_right (le_max_left C c) (by positivity))
  refine ⟨x, fun k hk => by ext i j; exact (hB g hg).1 i j k hk, ?_, ?_⟩
  · have := add (mono y (s := max C c * ‖S.z g‖) (by gcongr; nlinarith))
      (mono (quadratic_sub_and_cross_le (le_refl ‖S.z g‖) hc) (by rw [mul_comm]; gcongr; exact le_max_right _ _))
    have := mul (by positivity) (by positivity) (mul (by positivity) (by positivity) hb this) ha
    rw [sub_add_cancel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e', Matrix.mul_assoc, Matrix.mul_assoc, e',
      Matrix.mul_one, ← Matrix.mul_assoc] at this
    exact mono this (le_of_eq (by ring))
  · rw [← x]; exact mono y (by gcongr)
theorem linear_differential_operator_identity : absolute_value_growth := by
  rintro H p _ S ζ A c T κ _ _ ρ κ' _ _ ρ' L Θ scale_eq_1 h h' ⟨N₀, h₀, hL⟩
  obtain ⟨B, B', U, C, N₁, h₁, C1, e, e', hB⟩ := exists_bounded_inverse_basis h
  obtain ⟨D, D', V, E, N₂, h₂, decode_assignment, f, f', hD⟩ := exists_bounded_inverse_basis h'
  obtain ⟨N₃, h₃, l₃⟩ := (T.exists_spanning_field_generators N₁ h₁).2.2.1 N₂ h₂
  obtain ⟨N, hN, l⟩ := (T.exists_spanning_field_generators N₃ h₃).2.2.1 N₀ h₀
  have n1 : N ≤ N₁ := (l.trans inf_le_left).trans (l₃.trans inf_le_left)
  have power_growth_estimate_of_le_pow : N ≤ N₂ := (l.trans inf_le_left).trans (l₃.trans inf_le_right)
  obtain ⟨N', hN', l', t⟩ := H p S ζ A c T N hN
  set M := D' * S.up L * B with hM
  have shifted_commutator_sandwich_eq_zero : ∀ g ∈ N, V g * M.map (S.a g) = M * U g := fun g hg => by
    have a : V g = D' * (S.up (ρ' g) * D.map (S.a g)) := by
      rw [(hD g (power_growth_estimate_of_le_pow hg)).1, ← Matrix.mul_assoc, f', Matrix.one_mul]
    have b : D.map (S.a g) * D'.map (S.a g) = 1 := by rw [← matrix_map_action_mul_1, f, map_one_matrix]
    have d : S.up (ρ' g) * S.up L = S.up L * S.up (ρ g) := by rw [← up_mul_1, ← up_mul_1, hL g (l hg).2]
    calc _ = D' * (S.up (ρ' g) * (D.map (S.a g) * D'.map (S.a g)) * S.up L) * B.map (S.a g) := by
          simp only [a, hM, matrix_map_action_mul_1, map_matrix_up, Matrix.mul_assoc]
      _ = _ := by rw [b, Matrix.mul_one, d]; simp only [hM, Matrix.mul_assoc, (hB g (n1 hg)).1]
  have mul_106 : ∀ g ∈ N ⊓ S.χ.ker, U g = 1 ∧ V g = 1 := fun g hg => by
    have z : ‖S.z g‖ = 0 := by have : S.χ g = 1 := hg.2; simp [LocalMatrixApproximation.z, this]
    exact ⟨sub_eq_zero.1 (eval_eq_zero_iff_of_equiv fun ε e => mono (hB g (n1 hg.1)).2.2.1 (by rw [z, mul_zero]; exact e.le)),
      sub_eq_zero.1 (eval_eq_zero_iff_of_equiv fun ε e => mono (hD g (power_growth_estimate_of_le_pow hg.1)).2.2.1 (by rw [z, mul_zero]; exact e.le))⟩
  have p1 : (1 : ℝ) ≤ p ^ 5 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos)
  have nN := (T.exists_spanning_field_generators N hN).1
  obtain ⟨a, a1, ha⟩ := derivation_coordinate_valuation (S.up L)
  have main : ∀ γ ∈ N', S.χ γ ≠ 1 → ‖S.z γ‖ ≤ 1 / (2 * p ^ 5 * (C + E)) → M.map (S.a γ) = M := fun γ hγ c1 cont_diff_at_smul_fderiv_apply => by
    have h_loc_3893 := l' hγ
    choose! x0 y hy hx hxy _ ny using fun x hx => (t γ hγ c1 x hx).1
    let ThetaLevelHypotheses : Matrix κ' κ S.Λ → Prop := fun X => ∀ g ∈ N ⊓ S.χ.ker, X.map (S.a g) = X
    have fx : ∀ X, ThetaLevelHypotheses X → ∀ i j, S.ThetaLevelHypotheses (N ⊓ S.χ.ker) (X i j) := fun X h i j g hg => congrFun (congrFun (h g hg) i) j
    have fγ : ∀ X, ThetaLevelHypotheses X → ThetaLevelHypotheses (X.map (S.a γ)) := fun X h g hg => by
      have : γ⁻¹ * g * γ ∈ N ⊓ S.χ.ker := by simpa using (inferInstance : (N ⊓ S.χ.ker).Normal).conj_mem g hg γ⁻¹
      conv_rhs => rw [← h _ this]
      rw [matrix_map_action_mul, matrix_map_action_mul]; congr 3; group
    have weighted_polynomial_value : ThetaLevelHypotheses M := fun g hg => by simpa [mul_106 g hg] using shifted_commutator_sandwich_eq_zero g hg.1
    obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, -⟩ := hB γ (n1 h_loc_3893)
    obtain ⟨v1, v2, v3, -⟩ := hD γ (power_growth_estimate_of_le_pow h_loc_3893)
    have z0 := norm_nonneg (S.z γ)
    have hq : p ^ 5 * ((C + E) * ‖S.z γ‖) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at cont_diff_at_smul_fderiv_apply; nlinarith
    obtain ⟨d, d1, hd⟩ := derivation_coordinate_valuation M
    have key : ∀ n : ℕ, ∃ Y, ThetaLevelHypotheses Y ∧ (M - Y).map (S.a γ) = M - Y ∧ NormalizedWeightCoordinates (d * (1 / 2) ^ n) Y := fun n => by
      induction n with
      | zero => exact ⟨M, weighted_polynomial_value, by ext i j; simp, by simpa using hd⟩
      | succ n ih =>
        obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := ih
        set R := Y * (U γ - 1) - (V γ - 1) * Y.map (S.a γ) with hR
        have definable_relation_of_terms : ThetaLevelHypotheses R := fun g hg => by
          simp only [hR, map_action_sub, matrix_map_action_mul_1, map_one_matrix, mem_subfield_of_algebraic_sequence g (n1 hg.1), v2 g (power_growth_estimate_of_le_pow hg.1), mixed_anticommutator_eq_scaled_delta g hg, fγ Y mixed_anticommutator_eq_scaled_delta g hg]
        have nR : NormalizedWeightCoordinates (d * (1 / 2) ^ n * ((C + E) * ‖S.z γ‖)) R :=
          fg_adjoin_and_is_transcendence_basis (mul (by positivity) (by positivity) h_le_4472 (mono triple_sub_one_mul_eq_zero (by gcongr; linarith)))
            (by rw [mul_comm]; exact mul (by positivity) (by positivity) (mono v3 (by gcongr; linarith)) (normalized_weight_coordinates_map T γ h_le_4472))
        have valuation_cutoff_1 : ThetaLevelHypotheses (R.map y) := fun g hg => by ext i j; exact hy _ (fx R definable_relation_of_terms i j) g hg
        have hypersurface_presentation_inr : R = R.map x0 + ((R.map y).map (S.a γ) - R.map y) := by ext i j; exact hxy _ (fx R definable_relation_of_terms i j)
        have xR : (R.map x0).map (S.a γ) = R.map x0 := by ext i j; exact hx _ (fx R definable_relation_of_terms i j)
        refine ⟨R.map y, valuation_cutoff_1, ?_, fun i j => (ny _ (fx R definable_relation_of_terms i j)).trans ?_⟩
        · have w : (M - R.map y).map (S.a γ) - (M - R.map y) = (M - Y) * U γ - V γ * (M - Y) + R.map x0 := by
            have g1 : M.map (S.a γ) = M - Y + Y.map (S.a γ) := by rw [← y2, map_action_sub, sub_add_cancel]
            have g2 := shifted_commutator_sandwich_eq_zero γ h_loc_3893
            have lift_compatibility_of_intertwining : R.map x0 = R - ((R.map y).map (S.a γ) - R.map y) := eq_sub_of_add_eq hypersurface_presentation_inr.symm
            rw [g1, Matrix.mul_add] at g2
            rw [map_action_sub, g1, lift_compatibility_of_intertwining, Matrix.sub_mul M, ← g2]
            generalize (R.map y).map (S.a γ) = Z
            generalize R.map y = Z'
            rw [hR, Matrix.mul_sub Y, Matrix.sub_mul (V γ), Matrix.mul_one, Matrix.one_mul]
            abel
          have w' : ((M - R.map y).map (S.a γ) - (M - R.map y)).map (S.a γ) = (M - R.map y).map (S.a γ) - (M - R.map y) := by
            rw [w, Matrix.map_add _ (map_add _), xR, map_action_sub, matrix_map_action_mul_1, matrix_map_action_mul_1, y2, mem_subfield_of_algebraic_sequence γ (n1 h_loc_3893), v2 γ (power_growth_estimate_of_le_pow h_loc_3893)]
          ext i j
          refine (t γ hγ c1 _ (fx (M - R.map y) (fun g hg => by rw [map_action_sub, weighted_polynomial_value g hg, valuation_cutoff_1 g hg]) i j)).2.1 ?_
          exact congrFun (congrFun w' i) j
        · refine (mul_le_mul_of_nonneg_left (nR i j) (by positivity)).trans ?_
          rw [mul_left_comm, pow_succ (1 / 2 : ℝ), ← mul_assoc d]; gcongr
    refine sub_eq_zero.1 (eval_eq_zero_iff_of_equiv fun ε e => ?_)
    obtain ⟨n, hn⟩ := ((exists_iterate_stable_prime_subset (C := d) (q := 1 / 2) (by norm_num) (by norm_num)).eventually (ge_mem_nhds e)).exists
    obtain ⟨Y, -, y2, h_le_4472⟩ := key n
    have : M.map (S.a γ) - M = Y.map (S.a γ) - Y := by rw [map_action_sub] at y2; rw [sub_eq_iff_eq_add.1 y2]; abel
    rw [this]; exact mono (fg_adjoin_and_is_transcendence_basis (normalized_weight_coordinates_map T γ h_le_4472) h_le_4472) hn
  refine sub_eq_zero.1 (eval_eq_zero_iff_of_equiv fun ε e0 => ?_)
  obtain ⟨γ, hγ, c1, z0, cont_diff_at_smul_fderiv_apply⟩ := deep T hN' (ε := min (1 / (2 * p ^ 5 * (C + E))) (ε / (a * (C + E)))) (by positivity)
  have g := shifted_commutator_sandwich_eq_zero γ (l' hγ)
  rw [main γ hγ c1 (cont_diff_at_smul_fderiv_apply.trans (min_le_left _ _))] at g
  have g' : D * V γ * D' * S.up L = S.up L * (B * U γ * B') := by
    calc _ = D * (V γ * M) * B' := by simp only [hM, Matrix.mul_assoc, e, Matrix.mul_one]
      _ = D * D' * S.up L * (B * U γ * B') := by rw [g]; simp only [hM, Matrix.mul_assoc]
      _ = _ := by rw [f, Matrix.one_mul]
  have matrix_transform_complexity : S.z γ ≠ 0 := norm_pos_iff.1 z0
  have w : S.up L * Θ - scale_eq_1 * S.up L = (S.z γ)⁻¹ • ((D * V γ * D' - 1 - S.z γ • scale_eq_1) * S.up L -
      S.up L * (B * U γ * B' - 1 - S.z γ • Θ)) := by
    rw [eq_inv_smul_iff₀ matrix_transform_complexity]
    simp only [Matrix.sub_mul, Matrix.mul_sub, g', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub]
    abel
  rw [w]
  refine mono (quadratic_sub_and_cross_le (norm_inv _).le (r := a * ((C + E) * ‖S.z γ‖ ^ 2)) (fg_adjoin_and_is_transcendence_basis ?_ ?_)) ?_
  · rw [mul_comm]
    exact mul (by positivity) (by positivity) (mono (hD γ (power_growth_estimate_of_le_pow (l' hγ))).2.2.2 (by gcongr; linarith)) ha
  · exact mul (by positivity) (by positivity) ha (mono (hB γ (n1 (l' hγ))).2.2.2 (by gcongr; linarith))
  · have := (le_div_iff₀ (by positivity)).1 (cont_diff_at_smul_fderiv_apply.trans (min_le_right _ _))
    calc _ = ‖S.z γ‖ * (a * (C + E)) := by field_simp
      _ ≤ ε := this
end finite_scale_index.PadicIntertwinerCompatibility.X
