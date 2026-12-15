module

public import P.GaloisSeries_M82919

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace NumberFieldIdeals_3

variable [IsGalois K L]

theorem frobenius_pow_sub_pow_mem_1 {Q : Ideal (𝓞 L)} {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (j : ℕ) (y : 𝓞 L) :
    σ ^ j • y - y ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) ∈ Q := by
  rw [← Ideal.Quotient.eq]
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Ideal.Quotient.mk Q (σ • (σ ^ j • y)) =
        Ideal.Quotient.mk Q ((σ ^ j • y) ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) :=
      Ideal.Quotient.eq.mpr (by simpa using hσ (σ ^ j • y))
    rw [pow_succ', mul_smul, h1, map_pow, ih, ← map_pow, ← pow_mul, ← pow_succ]

theorem frobenius_pow_mem_ideal_pairs {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} [hQ : Q.IsPrime]
    (wed_100 : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) : (Q, σ ^ j) ∈ ideal_galois_pairs (L := L) v j := by
  refine ⟨hQ, wed_100, fun y => ?_⟩
  have h := frobenius_pow_sub_pow_mem_1 hσ j y
  rwa [show Q.under (𝓞 K) = v.asIdeal from wed_100] at h

theorem ideal_galois_pair_transport {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {Q : Ideal (𝓞 L)}
    {g τ : Gal(L/K)} (hg : (Q, g) ∈ ideal_galois_pairs (L := L) v j)
    (hτ : (Q, τ) ∈ ideal_galois_pairs (L := L) v j) : g * τ⁻¹ ∈ Q.inertia Gal(L/K) := by
  intro x
  simpa [mul_smul] using sub_mem (hg.2.2 (τ⁻¹ • x)) (hτ.2.2 (τ⁻¹ • x))

theorem mul_mem_of_add_weights {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {x : Ideal (𝓞 L) × Gal(L/K)}
    (hx : x ∈ ideal_galois_pairs (L := L) v j) {h : Gal(L/K)} (hh : h ∈ x.1.inertia Gal(L/K)) :
    (x.1, h * x.2) ∈ ideal_galois_pairs (L := L) v j := by
  refine ⟨hx.1, hx.2.1, fun y => ?_⟩
  have h2 := add_mem (hh (x.2 • y)) (hx.2.2 y)
  rwa [sub_add_sub_cancel, ← mul_smul] at h2

end NumberFieldIdeals_3

theorem frobenius_power_eq_character_pow [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : IdealCharacterData K)
    (hc : is_compatible_ideal_character ψ c) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    frobenius_power_value (fun g => (ψ g : ℂ)) v j = c.toFun v.asIdeal ^ j := by
  classical
  simp only [frobenius_power_value]
  set S := ideal_galois_pairs (L := L) v j with h_loc_17124
  have h_finite_95 : S.Finite := by
    refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod
      (Set.finite_univ (α := Gal(L/K)))).subset ?_
    rintro ⟨Q, g⟩ ⟨hQ, wed_100, -⟩
    exact ⟨⟨hQ, ⟨wed_100.symm⟩⟩, Set.mem_univ _⟩
  have h_loc_20321 := v.isMaximal
  obtain ⟨Q₀, h_arg_3479, h_arg_12009⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ₀, h_ne_zero_819⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q₀
  have h_loc_12384 : (Q₀, σ₀ ^ j) ∈ S := NumberFieldIdeals_3.frobenius_pow_mem_ideal_pairs h_arg_12009.over.symm h_ne_zero_819 j
  have hcard : (S.ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem h_loc_12384 h_finite_95)
  set F := h_finite_95.toFinset with h_loc_13165
  have hmaps : ∀ x ∈ F, Prod.fst x ∈ F.image Prod.fst := fun x hx => Finset.mem_image_of_mem _ hx
  have key : ∀ Q ∈ F.image Prod.fst, ∑ x ∈ F with x.1 = Q, (ψ x.2 : ℂ) =
      ∑ x ∈ F with x.1 = Q, c.toFun v.asIdeal ^ j := by
    intro Q hQ
    obtain ⟨x₀, h_arg_9022, rfl⟩ := Finset.mem_image.mp hQ
    have hx₀ : x₀ ∈ S := h_finite_95.mem_toFinset.mp h_arg_9022
    haveI : x₀.1.IsPrime := hx₀.1
    have h_loc_14332 : x₀.1.under (𝓞 K) = v.asIdeal := hx₀.2.1
    haveI : x₀.1.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under x₀.1 (by rw [h_loc_14332]; exact h_loc_20321)
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) x₀.1
    have hrec := hc x₀.1 σ hσ
    rw [h_loc_14332] at hrec
    have hτ : (x₀.1, σ ^ j) ∈ S := NumberFieldIdeals_3.frobenius_pow_mem_ideal_pairs hx₀.2.1 hσ j
    by_cases standard_coordinate_data : ∀ g ∈ x₀.1.inertia Gal(L/K), ψ g = 1
    · rw [if_pos standard_coordinate_data] at hrec
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
      have hxS : (x₀.1, x.2) ∈ S := by rw [← hxQ]; exact h_finite_95.mem_toFinset.mp hxF
      have h1 := standard_coordinate_data _ (NumberFieldIdeals_3.ideal_galois_pair_transport hxS hτ)
      rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at h1
      rw [hrec, h1, Units.val_pow_eq_pow_val]
    · rw [if_neg standard_coordinate_data] at hrec
      rw [hrec, zero_pow (by omega), Finset.sum_const_zero]
      push_neg at standard_coordinate_data
      obtain ⟨h₀, hh₀, hψ⟩ := standard_coordinate_data
      have h_loc_20222 : ∑ x ∈ F with x.1 = x₀.1, (ψ x.2 : ℂ) =
          ∑ x ∈ F with x.1 = x₀.1, (ψ h₀ : ℂ) * (ψ x.2 : ℂ) := by
        refine Finset.sum_nbij' (fun x => (x.1, h₀⁻¹ * x.2)) (fun x => (x.1, h₀ * x.2))
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨h_finite_95.mem_toFinset.mpr ?_, hxQ⟩
          exact NumberFieldIdeals_3.mul_mem_of_add_weights (h_finite_95.mem_toFinset.mp hxF) (hxQ ▸ inv_mem hh₀)
        · intro x hx
          obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨h_finite_95.mem_toFinset.mpr ?_, hxQ⟩
          exact NumberFieldIdeals_3.mul_mem_of_add_weights (h_finite_95.mem_toFinset.mp hxF) (hxQ ▸ hh₀)
        · intro x _
          simp
        · intro x _
          simp
        · intro x _
          simp
      have ha : (ψ h₀ : ℂ) ≠ 1 := fun h => hψ (Units.val_eq_one.mp h)
      rw [← Finset.mul_sum] at h_loc_20222
      have h2 : ((ψ h₀ : ℂ) - 1) * ∑ x ∈ F with x.1 = x₀.1, (ψ x.2 : ℂ) = 0 := by
        rw [sub_mul, one_mul, ← h_loc_20222, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha)
  have hsum : ∑ᶠ x ∈ S, (ψ x.2 : ℂ) = S.ncard * c.toFun v.asIdeal ^ j := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_finite_95, Set.ncard_eq_toFinset_card S h_finite_95, ← h_loc_13165,
      ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl key,
      Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ hcard]

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations
