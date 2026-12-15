import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Topology Equiv

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1)

variable {d : ℕ}

private def lex_coordinate (y : Space_1 d) (i : Fin d) : ℝ ×ₗ ℝ := toLex ((y i).re, (y i).im)

private def finrank_add_one_of_cyclic_ker (y : Space_1 d) : Perm (Fin d) := (Tuple.sort (lex_coordinate y))⁻¹

private theorem complex_key_lt_iff (y y' : Space_1 d) (i j : Fin d) :
    lex_coordinate y i < lex_coordinate y' j ↔ (y i).re < (y' j).re ∨ (y i).re = (y' j).re ∧ (y i).im < (y' j).im :=
  Prod.Lex.toLex_lt_toLex

private theorem lex_coordinate_injective {y : Space_1 d} (hy : Function.Injective y) :
    Function.Injective (lex_coordinate y) := by
  intro i j h
  apply hy
  simp only [lex_coordinate, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private theorem rank_lt_iff_key_lt {y : Space_1 d} (hy : Function.Injective y) (i j : Fin d) :
    finrank_add_one_of_cyclic_ker y i < finrank_add_one_of_cyclic_ker y j ↔ lex_coordinate y i < lex_coordinate y j := by
  have hm : StrictMono (lex_coordinate y ∘ Tuple.sort (lex_coordinate y)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((lex_coordinate_injective hy).comp (Tuple.sort _).injective)
  have h := hm.lt_iff_lt (a := finrank_add_one_of_cyclic_ker y i) (b := finrank_add_one_of_cyclic_ker y j)
  simp only [Function.comp_apply, finrank_add_one_of_cyclic_ker, Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h.symm

private def KahlerPerturbation (y y' : Space_1 d) : Prop :=
  ∀ i j, ((y i).re < (y j).re → (y' i).re < (y' j).re) ∧ ((y i).im < (y j).im → (y' i).im < (y' j).im)

private theorem eventually_kahler_perturbation (y : Space_1 d) : ∀ᶠ y' in 𝓝 y, KahlerPerturbation y y' := by
  unfold KahlerPerturbation
  simp only [eventually_all]
  intro i j
  have twisted_real_part_cosine_bound : ∀ k, Continuous fun y' : Space_1 d => (y' k).re := fun k =>
    Complex.continuous_re.comp (continuous_apply k)
  have has_fderiv_at_im_of_has_deriv_at : ∀ k, Continuous fun y' : Space_1 d => (y' k).im := fun k =>
    Complex.continuous_im.comp (continuous_apply k)
  refine Eventually.and ?_ ?_
  · by_cases h : (y i).re < (y j).re
    · filter_upwards [(twisted_real_part_cosine_bound i).continuousAt.eventually_lt (twisted_real_part_cosine_bound j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (y i).im < (y j).im
    · filter_upwards [(has_fderiv_at_im_of_has_deriv_at i).continuousAt.eventually_lt (has_fderiv_at_im_of_has_deriv_at j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem re_exp_neg_mul_i_mul (φ : ℝ) (w : ℂ) :
    (Complex.exp (-φ * Complex.I) * w).re = w.re * Real.cos φ + w.im * Real.sin φ := by
  rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

private theorem projected_difference_pos {S : Finset (Fin d)} {y : Space_1 d} {φ : ℝ} (h : FilteredValuationUnit S y φ) {i j : Fin d}
    (hi : i ∈ S) (hj : j ∉ S) : 0 < (y j - y i).re * Real.cos φ + (y j - y i).im * Real.sin φ := by
  have := h i hi j hj
  rwa [re_exp_neg_mul_i_mul] at this

private theorem sin_sign_of_floor_pi (φ : ℝ) :
    (Even ⌊φ / Real.pi⌋ → 0 ≤ Real.sin φ) ∧ (¬Even ⌊φ / Real.pi⌋ → Real.sin φ ≤ 0) := by
  set k := ⌊φ / Real.pi⌋
  have hk : (k : ℝ) * Real.pi ≤ φ := by
    have := Int.floor_le (φ / Real.pi)
    rwa [le_div_iff₀ Real.pi_pos] at this
  have hk' : φ < (k + 1) * Real.pi := by
    have := Int.lt_floor_add_one (φ / Real.pi)
    rwa [div_lt_iff₀ Real.pi_pos] at this
  have h_mem_2166 : Real.sin φ = (-1) ^ k * Real.sin (φ - k * Real.pi) := by
    rw [← Real.sin_add_int_mul_pi, sub_add_cancel]
  have ht : 0 ≤ Real.sin (φ - k * Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [h_mem_2166, he.neg_one_zpow, one_mul]
    exact ht
  · rw [h_mem_2166, (Int.not_even_iff_odd.mp ho).neg_one_zpow]
    linarith

private theorem real_part_order_of_parity {S : Finset (Fin d)} {y : Space_1 d} {k : ℤ} (h : FilteredValuationUnit S y (k * Real.pi))
    {i j : Fin d} (hi : i ∈ S) (hj : j ∉ S) :
    (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re) := by
  have := projected_difference_pos h hi hj
  rw [Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero, Complex.sub_re] at this
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [he.neg_one_zpow] at this
    linarith
  · rw [(Int.not_even_iff_odd.mp ho).neg_one_zpow] at this
    linarith

private theorem lift_one_1 (B : ResidualSubgroupSequence d) : B.lift 1 = 1 := by
  have h := B.lift_mul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

private theorem perturbation_transition_cocycle {x x' x'' : Space_1 d} (hx : Function.Injective x)
    (hx' : Function.Injective x') (hx'' : Function.Injective x'') (h₁ : KahlerPerturbation x x')
    (h₂ : KahlerPerturbation x' x'') : perm_related (finrank_add_one_of_cyclic_ker x' * (finrank_add_one_of_cyclic_ker x)⁻¹) (finrank_add_one_of_cyclic_ker x'' * (finrank_add_one_of_cyclic_ker x')⁻¹) := by
  intro p q hpq hqp
  obtain ⟨i, rfl⟩ := (finrank_add_one_of_cyclic_ker x).surjective p
  obtain ⟨j, rfl⟩ := (finrank_add_one_of_cyclic_ker x).surjective q
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hqp ⊢
  rw [rank_lt_iff_key_lt hx, complex_key_lt_iff] at hpq
  rw [rank_lt_iff_key_lt hx', complex_key_lt_iff] at hqp
  rw [rank_lt_iff_key_lt hx'', complex_key_lt_iff]
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ i j).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have has_fderiv_at_im_of_has_deriv_at := (h₁ i j).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ j i).1 h')
    · linarith

private def configuration_transport (B : ResidualSubgroupSequence d) (y y' : {y : Space_1 d // Function.Injective y}) : B.G :=
  B.lift (finrank_add_one_of_cyclic_ker y'.1 * (finrank_add_one_of_cyclic_ker y.1)⁻¹)

private theorem residual_kernel_continuous (B : ResidualSubgroupSequence d) : kernel_continuity_condition (configuration_transport B) := by
  refine ⟨fun x => by simp [configuration_transport, lift_one_1], fun x => ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (eventually_kahler_perturbation x.1)] with x' h₁
  filter_upwards [(continuous_subtype_val.tendsto x').eventually (eventually_kahler_perturbation x'.1)] with x'' h₂
  simp only [configuration_transport]
  rw [← B.lift_mul _ _ (perturbation_transition_cocycle x.2 x'.2 x''.2 h₁ h₂)]
  congr 1
  group

private def residual_subset_power (B : ResidualSubgroupSequence d) (P : Finset (Fin d)) (k : ℤ) : B.T :=
  (B.z ^ (k / 2)) (if Even k then B.low P else B.high P)

private theorem smul_commute_zpow (B : ResidualSubgroupSequence d) (g : B.G) (n : ℤ) (t : B.T) :
    g • (B.z ^ n) t = (B.z ^ n) (g • t) := by
  have hc : Commute B.z (MulAction.toPerm g) := Equiv.ext fun t => by
    simp [Perm.mul_apply, B.eval_smul_coordinate]
  have := congrArg (fun f : Perm B.T => f t) (hc.zpow_left n).eq
  simpa [Perm.mul_apply] using this.symm

private theorem section_add_two (B : ResidualSubgroupSequence d) (P : Finset (Fin d)) (k : ℤ) :
    residual_subset_power B P (k + 2) = B.z (residual_subset_power B P k) := by
  have h₁ : (k + 2) / 2 = 1 + k / 2 := by omega
  have h₂ : Even (k + 2) ↔ Even k := by simp [parity_simps]
  simp only [residual_subset_power, h₁, h₂, zpow_add, zpow_one, Perm.mul_apply]

private theorem map_nonempty_and_ne_univ {S : Finset (Fin d)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (y : Space_1 d) :
    (S.map (finrank_add_one_of_cyclic_ker y).toEmbedding).Nonempty ∧ S.map (finrank_add_one_of_cyclic_ker y).toEmbedding ≠ Finset.univ := by
  refine ⟨hS.map, fun h => hS' ?_⟩
  ext i
  have := h ▸ Finset.mem_univ (finrank_add_one_of_cyclic_ker y i)
  simpa [Finset.mem_map_equiv] using this

private theorem map_translate_cancel (y y' : Space_1 d) (S : Finset (Fin d)) :
    (S.map (finrank_add_one_of_cyclic_ker y).toEmbedding).map (finrank_add_one_of_cyclic_ker y' * (finrank_add_one_of_cyclic_ker y)⁻¹).toEmbedding = S.map (finrank_add_one_of_cyclic_ker y').toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext i
  simp

private theorem section_eq_of_perturbation (B : ResidualSubgroupSequence d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y y' : Space_1 d} (hy : Function.Injective y) (hy' : Function.Injective y')
    (hn : KahlerPerturbation y y') {φ : ℝ} (hsep : FilteredValuationUnit S y φ) :
    residual_subset_power B (S.map (finrank_add_one_of_cyclic_ker y').toEmbedding) ⌊φ / Real.pi⌋ =
      B.lift (finrank_add_one_of_cyclic_ker y' * (finrank_add_one_of_cyclic_ker y)⁻¹) • residual_subset_power B (S.map (finrank_add_one_of_cyclic_ker y).toEmbedding) ⌊φ / Real.pi⌋ := by
  obtain ⟨hP, hP'⟩ := map_nonempty_and_ne_univ hS hS' y
  have nonvanishing_on_closed_ball_of_frequently := B.subtype_ext_eq _ hP hP'
  simp only [residual_subset_power, smul_commute_zpow]
  congr 1
  split_ifs with he
  · rw [(nonvanishing_on_closed_ball_of_frequently.1 _ ?_), map_translate_cancel]
    intro p hp q hq hqp
    obtain ⟨i, rfl⟩ := (finrank_add_one_of_cyclic_ker y).surjective p
    obtain ⟨j, rfl⟩ := (finrank_add_one_of_cyclic_ker y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [rank_lt_iff_key_lt hy, complex_key_lt_iff] at hqp
    rw [rank_lt_iff_key_lt hy', complex_key_lt_iff]
    rcases hqp with h | ⟨h, h'⟩
    · exact Or.inl ((hn j i).1 h)
    · have := projected_difference_pos hsep hp hq
      have hs := (sin_sign_of_floor_pi φ).1 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith
  · rw [(nonvanishing_on_closed_ball_of_frequently.2.1 _ ?_), map_translate_cancel]
    intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := (finrank_add_one_of_cyclic_ker y).surjective p
    obtain ⟨j, rfl⟩ := (finrank_add_one_of_cyclic_ker y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [rank_lt_iff_key_lt hy, complex_key_lt_iff] at hpq
    rw [rank_lt_iff_key_lt hy', complex_key_lt_iff]
    rcases hpq with h | ⟨h, h'⟩
    · exact Or.inl ((hn i j).1 h)
    · have := projected_difference_pos hsep hp hq
      have hs := (sin_sign_of_floor_pi φ).2 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith

private theorem real_part_separation_criterion (B : ResidualSubgroupSequence d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y : Space_1 d} (hy : Function.Injective y) {k : ℤ}
    (h : ∀ i ∈ S, ∀ j ∉ S, (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re)) :
    residual_subset_power B (S.map (finrank_add_one_of_cyclic_ker y).toEmbedding) (k - 1) = residual_subset_power B (S.map (finrank_add_one_of_cyclic_ker y).toEmbedding) k := by
  obtain ⟨hP, hP'⟩ := map_nonempty_and_ne_univ hS hS' y
  have nonvanishing_on_closed_ball_of_frequently := B.subtype_ext_eq _ hP hP'
  simp only [residual_subset_power]
  by_cases he : Even k
  · have ho : ¬Even (k - 1) := by simp [he]
    have hq : (k - 1) / 2 = k / 2 - 1 := by obtain ⟨m, rfl⟩ := he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, nonvanishing_on_closed_ball_of_frequently.2.2.2 ?_, zpow_sub_one, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (finrank_add_one_of_cyclic_ker y).surjective p
    obtain ⟨j, rfl⟩ := (finrank_add_one_of_cyclic_ker y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [rank_lt_iff_key_lt hy, complex_key_lt_iff]
    exact Or.inl ((h i hp j hq).1 he)
  · have ho : Even (k - 1) := by simpa [Int.even_sub] using he
    have hq : (k - 1) / 2 = k / 2 := by
      obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, nonvanishing_on_closed_ball_of_frequently.2.2.1 ?_]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (finrank_add_one_of_cyclic_ker y).surjective p
    obtain ⟨j, rfl⟩ := (finrank_add_one_of_cyclic_ker y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [rank_lt_iff_key_lt hy, complex_key_lt_iff]
    exact Or.inl ((h i hp j hq).2 he)

private theorem eventually_floor_div_pi (φ : ℝ) : ∀ᶠ φ' in 𝓝 φ, ⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
    (⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) := by
  set k := ⌊φ / Real.pi⌋
  have hc : Tendsto (fun φ' : ℝ => φ' / Real.pi) (𝓝 φ) (𝓝 (φ / Real.pi)) :=
    (continuous_id.div_const _).tendsto φ
  have hlo := Int.floor_le (φ / Real.pi)
  have hhi := Int.lt_floor_add_one (φ / Real.pi)
  have h₁ : ∀ᶠ φ' in 𝓝 φ, (k : ℝ) - 1 < φ' / Real.pi := hc.eventually (lt_mem_nhds (by linarith))
  have h₂ : ∀ᶠ φ' in 𝓝 φ, φ' / Real.pi < k + 1 := hc.eventually (gt_mem_nhds hhi)
  by_cases hk : (k : ℝ) < φ / Real.pi
  · filter_upwards [h₂, hc.eventually (lt_mem_nhds hk)] with φ' a b
    left
    rw [Int.floor_eq_iff]
    exact ⟨b.le, a⟩
  · have hr : φ / Real.pi = k := le_antisymm (not_lt.mp hk) hlo
    filter_upwards [h₁, h₂] with φ' a b
    by_cases hk' : (k : ℝ) ≤ φ' / Real.pi
    · left
      rw [Int.floor_eq_iff]
      exact ⟨hk', b⟩
    · right
      refine ⟨?_, ?_⟩
      · rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · rw [div_eq_iff Real.pi_ne_zero] at hr
        exact hr

private theorem floor_div_pi_add_two_pi (φ : ℝ) :
    ⌊(φ + 2 * Real.pi) / Real.pi⌋ = ⌊φ / Real.pi⌋ + 2 := by
  rw [add_div, mul_div_assoc, div_self Real.pi_ne_zero, mul_one, Int.floor_add_ofNat]

theorem finite_real_separation_condition : meromorphic_continuity_condition_5 := by
  intro d B
  refine ⟨configuration_transport B, residual_kernel_continuous B, fun S hS hS' =>
    ⟨fun x => residual_subset_power B (S.map (finrank_add_one_of_cyclic_ker x.1.1).toEmbedding) ⌊x.2 / Real.pi⌋, fun x hx => ?_,
      fun y φ => ?_⟩⟩
  · obtain ⟨⟨y, hy⟩, φ⟩ := x
    have h_loc_19040 : ∀ᶠ x' : {y : Space_1 d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        KahlerPerturbation y x'.1.1 :=
      ((continuous_subtype_val.comp continuous_fst).tendsto _).eventually (eventually_kahler_perturbation y)
    have hangle : ∀ᶠ x' : {y : Space_1 d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        ⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
          (⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) :=
      Tendsto.eventually (continuous_snd.tendsto ((⟨y, hy⟩, φ) : {y : Space_1 d // Function.Injective y} × ℝ))
        (eventually_floor_div_pi φ)
    filter_upwards [h_loc_19040, hangle] with x' h₁ h₂
    simp only [configuration_transport]
    rw [← section_eq_of_perturbation B hS hS' hy x'.1.2 h₁ hx]
    rcases h₂ with h | ⟨h, hφ⟩
    · rw [h]
    · rw [h]
      refine real_part_separation_criterion B hS hS' x'.1.2 fun i hi j hj => ?_
      have hs := real_part_order_of_parity (hφ ▸ hx : FilteredValuationUnit S y (⌊φ / Real.pi⌋ * Real.pi)) hi hj
      exact ⟨fun he => (h₁ i j).1 (hs.1 he), fun ho => (h₁ j i).1 (hs.2 ho)⟩
  · simp only
    rw [floor_div_pi_add_two_pi]
    exact section_add_two B _ _

end w_arith.PolynomialLinearAlgebra_1.Order
