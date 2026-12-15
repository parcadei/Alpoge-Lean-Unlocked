module
public import P.IsScalarMatrix_M39924
public import P.SymplecticValuationWeierstrassBound_M62728
public import P.DetMapIntCastReal_M15446
public import P.GaloisWeierstrassReduction_M38337
public import P.ExistsValuationOverPrime_M30408

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma valuation_lt_one_of_order_pos_2 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (h : 0 < finite_place_order v x) : v.valuation F x < 1 := by
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    simp [finite_place_order, h0] at h
  unfold finite_place_order at h
  rw [← WithZero.log_lt_log h0 one_ne_zero, WithZero.log_one]
  omega

private lemma finite_place_order_pos_of_valuation_lt_one {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < finite_place_order v x := by
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  unfold finite_place_order
  omega

private lemma finite_place_order_neg {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) : finite_place_order v (-x) = finite_place_order v x := by
  simp [finite_place_order, Valuation.map_neg]

private lemma finite_place_valuation_nat_cast_le_one {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact v.map_add_le ih (by simp)

theorem large_prime_galois_bound {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modular_discriminant (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = modular_torsion_coordinate k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (h_le_2181 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : WeierstrassLevelStructure L M W p κ ζ) (h_le_3896 : jInv_1 W = j 0) (γ₀ : SL(2, ℤ)) (h_loc_6163 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (h_loc_367 : ∀ c : ℕ, c = 0 ∨ c = 1728 → complex_subfield_parameter_condition κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (h_loc_1282 : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (modular_discriminant (ofComplex z) - modular_discriminant (τ 1)) ^ e * H z)
    (ρ : M') (hρ : κ' ρ = H (τ 1)) (h_lt_505 : ρ ≠ 0) (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (h₁ : prime_lies_over w' w'') (h₂ : prime_lies_over w'' w) (g : ℝ)
    (hw : finite_place_order w (6 * p : L) = 0 ∧ 0 ≤ finite_place_order w (j 0) ∧ 0 < g ∧ g ≤ finite_place_order w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < finite_place_order w (j 0 - c) → g ≤ finite_place_order w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    ((prime_ideal_index_1 (F := M) w' * prime_ideal_index_1 (F := L) w'' : ℕ) : ℝ) * ⌈g⌉₊ *
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) ≤ finite_place_order w' ρ := by
  obtain ⟨h_le_5332, h_arg_10764, hg, h_ne_zero_181, mem_bot_of_is_algebraic, S, hS, trace_bound_of_entry_bounds, h_loc_3362⟩ := hw
  subst hκ'
  subst h_le_2181
  set K := κ'.fieldRange with h_loc_10744
  obtain ⟨v', ring_hom_ext_of_surjective_mod, hv'⟩ := exists_valuation_over_prime κ' w'' w' h₁
  let f : L →+* K := κ'.rangeRestrictField.comp ((algebraMap M M').comp (algebraMap L M))
  have hfe : ∀ (x : L) (y : ℂ) (hy : y ∈ K), (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y →
      (⟨y, hy⟩ : K) = f x := fun x y hy h => Subtype.ext h.symm
  have h_loc_12454 : ∀ y : ℂ, ∀ x : L, (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y → y ∈ K :=
    fun y x h => h ▸ ⟨algebraMap M M' (algebraMap L M x), rfl⟩
  set e₂ := prime_ideal_index_1 (F := L) w'' with h_arg_3843
  set e₁ := prime_ideal_index_1 (F := M) w' with h_arg_14571
  have he₂ : 0 < e₂ := w''.asIdeal.ramificationIdx_pos (𝓞 L)
  have he₁ : 0 < e₁ := w'.asIdeal.ramificationIdx_pos (𝓞 M)
  have hvf : ∀ x : L, x ≠ 0 → v' (f x) = (2 : ℝ≥0) ^ (-((e₂ : ℝ) * finite_place_order w x)) := by
    intro x hx
    have h := ring_hom_ext_of_surjective_mod (algebraMap L M x) ((_root_.map_ne_zero _).2 hx)
    rw [finite_place_order_map h₂] at h
    refine h.trans ?_
    rw [← NNReal.rpow_intCast]
    push_cast
    rfl
  have h_loc_17266 : ∀ (x : L) (n : ℕ), (n : ℤ) ≤ finite_place_order w x →
      v' (f x) ≤ (2 : ℝ≥0) ^ (-((e₂ : ℝ) * n)) := by
    intro x n hn
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (n : ℝ) ≤ finite_place_order w x := by exact_mod_cast hn
    exact neg_le_neg (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
  have h_loc_16998 : ∀ x : L, w.valuation L x < 1 → v' (f x) < 1 := by
    intro x hx1
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_lt_one_of_one_lt_of_neg one_lt_two
    have h1 : (0 : ℝ) < finite_place_order w x := by exact_mod_cast finite_place_order_pos_of_valuation_lt_one hx hx1
    have h2 : (0 : ℝ) < e₂ := by exact_mod_cast he₂
    exact neg_neg_of_pos (mul_pos h2 h1)
  have hceil : ∀ o : ℤ, g ≤ o → ((⌈g⌉₊ : ℕ) : ℤ) ≤ o := by
    intro o ho
    have h1 := Nat.ceil_lt_add_one hg.le
    have h2 : (((⌈g⌉₊ : ℕ) : ℤ) : ℝ) < ((o + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast h2)
  set ε : ℝ≥0 := (2 : ℝ≥0) ^ (-((e₂ : ℝ) * ⌈g⌉₊)) with h_arg_3884
  have hε : 0 < ε := NNReal.rpow_pos two_pos
  have congruent_one_pow : ε ≤ 1 := by
    rw [h_arg_3884, ← NNReal.rpow_zero 2]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (0 : ℝ) ≤ (e₂ : ℝ) * ⌈g⌉₊ := by positivity
    linarith
  have degree_budget : modular_discriminant (τ 0) ∈ K := h_loc_12454 _ _ (hτ 0).1
  have hj₁ : modular_discriminant (τ 1) ∈ K := h_loc_12454 _ _ (hτ 1).1
  have h_loc_7967 : ∀ k a, modular_torsion_coordinate k p a (τ 0) ∈ K := fun k a => h_loc_12454 _ _ ((hτ 0).2.2.2 k a)
  have h_loc_16821 : ∀ k a, modular_torsion_coordinate k p a (τ 1) ∈ K := fun k a => h_loc_12454 _ _ ((hτ 1).2.2.2 k a)
  have hHK : H (τ 1) ∈ K := hρ ▸ ⟨ρ, rfl⟩
  have hinj := ((κ'.comp (algebraMap M M')).comp (algebraMap L M)).injective
  have h0 : modular_discriminant (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (_root_.map_ne_zero _).2 (hτ 1).2.1
  have h1728 : modular_discriminant (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply hinj
    rw [h, map_ofNat]
  have h_loc_4019 : ∀ k a, a ≠ 0 → v' (⟨_, h_loc_16821 k (S.mulVec a)⟩ - ⟨_, h_loc_7967 k a⟩) < 1 := by
    intro k a ha
    rw [hfe _ _ _ ((hτ 1).2.2.2 k _), hfe _ _ _ ((hτ 0).2.2.2 k a), ← map_sub]
    exact h_loc_16998 _ (h_loc_3362 k a ha)
  have h_loc_8553 : v' (⟨_, hj₁⟩ - ⟨_, degree_budget⟩) ≤ ε := by
    rw [hfe _ _ _ (hτ 1).1, hfe _ _ _ (hτ 0).1, ← map_sub]
    apply h_loc_17266
    rw [← neg_sub, finite_place_order_neg]
    exact hceil _ h_ne_zero_181
  have hbound : v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
    have hell : ∀ c : ℕ, (c = 0 ∨ c = 1728) → 0 < finite_place_order w (j 0 - c) →
        v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
      intro c hc hpos
      have extension_size_le : (c : L) = 0 ∨ (c : L) = 1728 := by
        rcases hc with rfl | rfl
        · simp
        · right; norm_num
      have hjc : w.valuation L (jInv_1 W - c) < 1 := by
        rw [h_le_3896]
        exact valuation_lt_one_of_order_pos_2 hpos
      have h_loc_12510 : v' (⟨_, degree_budget⟩ - (c : K)) ≤ ε := by
        rw [hfe _ _ _ (hτ 0).1, ← map_natCast f c, ← map_sub]
        exact h_loc_17266 _ _ (hceil _ (mem_bot_of_is_algebraic _ extension_size_le hpos))
      have h_loc_16396 : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε := by
        have : (⟨_, hj₁⟩ - (c : K) : K) = (⟨_, hj₁⟩ - ⟨_, degree_budget⟩) + (⟨_, degree_budget⟩ - (c : K)) := by ring
        rw [this]
        exact v'.map_add_le h_loc_8553 h_loc_12510
      exact galois_weierstrass_reduction hp hζ hΔ P h₂ h_le_5332 hc hjc K
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' ring_hom_ext_of_surjective_mod (h_loc_367 c hc) hR ψ S hψ hS trace_bound_of_entry_bounds (τ 0) (τ 1) γ₀
        h_loc_6163 degree_budget hj₁ h0 h1728 h_loc_7967 h_loc_16821 h_loc_4019 ε hε congruent_one_pow h_loc_12510 h_loc_16396 e hle H hH.continuousAt h_loc_1282 hHK
    by_cases hc0 : 0 < finite_place_order w (j 0 - ((0 : ℕ) : L))
    · exact hell 0 (Or.inl rfl) hc0
    by_cases hc1 : 0 < finite_place_order w (j 0 - ((1728 : ℕ) : L))
    · exact hell 1728 (Or.inr rfl) hc1
    simp only [Nat.cast_zero, sub_zero, not_lt] at hc0
    have h_ne_151 : finite_place_order w (j 0) = 0 := le_antisymm hc0 h_arg_10764
    have hu : v' ⟨_, degree_budget⟩ = 1 := by
      rw [hfe _ _ _ (hτ 0).1, hvf _ (hτ 0).2.1, h_ne_151]
      simp
    have hu' : v' (⟨_, degree_budget⟩ - 1728) = 1 := by
      have eva_108 : j 0 - 1728 ≠ 0 := sub_ne_zero.2 (hτ 0).2.2.1
      have hf : (⟨_, degree_budget⟩ - 1728 : K) = f (j 0 - 1728) := by
        rw [hfe _ _ _ (hτ 0).1, map_sub, map_ofNat]
      apply le_antisymm
      · rw [sub_eq_add_neg]
        apply v'.map_add_le (le_of_eq hu)
        rw [Valuation.map_neg]
        exact_mod_cast finite_place_valuation_nat_cast_le_one v' 1728
      · rw [hf, hvf _ eva_108, ← NNReal.rpow_zero 2]
        apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
        have : (finite_place_order w (j 0 - 1728) : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 (by exact_mod_cast hc1))
        have : (0 : ℝ) ≤ e₂ := Nat.cast_nonneg _
        nlinarith
    have h_loc_6545 : v' ((6 * p : ℕ) : K) = 1 := by
      have abv_100 : (6 * p : L) ≠ 0 := by
        have : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Fact.out : p.Prime).pos; omega)
        exact_mod_cast this
      have : ((6 * p : ℕ) : K) = f (6 * p : L) := by rw [← map_natCast f]; push_cast; rfl
      rw [this, hvf _ abv_100, h_le_5332]
      simp
    have hcyc : ∀ x ∈ prime_complex_subring p, x ∈ K := by
      have hle : prime_complex_subring p ≤ K.toSubring := by
        rw [prime_complex_subring, Subring.closure_le, Set.singleton_subset_iff]
        have hprim : IsPrimitiveRoot ((κ'.comp (algebraMap M M')) ζ) p :=
          hζ.map_of_injective (κ'.comp (algebraMap M M')).injective
        have ten_101 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
          rw [← AddChar.map_nsmul_eq_pow]
          simp
        obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one ten_101
        rw [← hi]
        exact pow_mem (⟨algebraMap M M' ζ, rfl⟩ : (κ'.comp (algebraMap M M')) ζ ∈ K) i
      exact fun x hx => hle hx
    have hgen := fourier_family_valuation_bound hp K v' hcyc h_loc_6545 hR ψ S hψ hS trace_bound_of_entry_bounds (τ 0) (τ 1)
      degree_budget hj₁ h0 h1728 hu hu' h_loc_7967 h_loc_16821 (h_loc_4019 0) ε hε congruent_one_pow h_loc_8553 e hle H hH.continuousAt h_loc_1282 hHK
    refine hgen.trans (NNReal.rpow_le_rpow_of_exponent_ge hε congruent_one_pow ?_)
    have : (0 : ℝ) ≤ (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by positivity
    linarith
  have h_loc_9004 : (⟨H (τ 1), hHK⟩ : K) = ⟨κ' ρ, ρ, rfl⟩ := Subtype.ext hρ.symm
  rw [h_loc_9004, hv' ρ h_lt_505, h_arg_3884, ← NNReal.rpow_mul] at hbound
  set x : ℝ := (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e
  have h_loc_13122 : (0 : ℝ) < e₁ := by exact_mod_cast he₁
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : -(finite_place_order w' ρ : ℝ) / e₁ ≤ -((e₂ : ℝ) * ⌈g⌉₊) * x := by
    by_contra hlt
    push Not at hlt
    exact absurd hbound (not_le.2 (NNReal.rpow_lt_rpow_of_exponent_lt one_lt_two hlt))
  rw [div_le_iff₀ h_loc_13122] at parabolic_lie_automorphism_exp_of_nilpotent_ad
  push_cast
  nlinarith

end Corollaries_1.SubspaceDegree
