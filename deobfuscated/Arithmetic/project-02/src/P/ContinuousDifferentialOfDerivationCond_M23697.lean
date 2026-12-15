import P.PlaneInterpolationBound_M03148

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem not_coprime_triple_sequence_1 (admissible_polynomial_family_estimate : differential_field_hypothesis) {g : ℕ} {C : FixedPairDecomposition ℂ g} (hg : 0 < g) (hC : C.theta_value_entry_nonvanishing)
    (hn : IsIntegrallyClosed C.ring) : ¬ C.CoprimeTripleSequence := by
  rintro ⟨T, hT, ten_101⟩
  have h_loc_11985 := admissible_polynomial_family_estimate.1 g C hC
  obtain ⟨B, -, hB, -, -, -, hBA⟩ := (admissible_polynomial_family_estimate.2 C.ring g h_loc_11985).2.2.2
  have hint : IsIntegral C.ring T :=
    IsIntegral.of_pow (n := 2 * g) (by omega) (isIntegral_algebraMap (x := (⟨_, ten_101 _ le_rfl⟩ : C.ring)))
  have hmem : T ∈ C.ring := hBA.1 hn ▸ (hB T).2 ⟨hint, _, ten_101 _ le_rfl, pow_ne_zero _ hT.local_factor_congruence,
    pow_succ T (2 * g) ▸ ten_101 _ (Nat.le_succ _)⟩
  have hempty : {j : ℕ | ∀ y ∈ C.ring, y.order ≠ -j} = ∅ := eq_empty_of_forall_notMem fun j hj =>
    hj _ (pow_mem hmem j) (by simpa using (hT.pow j).dirichlet_series_factorization)
  have h := h_loc_11985.2
  rw [hempty, encard_empty] at h
  exact hg.ne (Nat.cast_injective (R := ℕ∞) h)

theorem continuous_differential_of_derivation_conditions : field_derivation_compatibility := by
  intro cl admissible_polynomial_family_estimate pf mm invariant_eq_prod_one_sub_sq exists_ring_maps_with_nilpotent_images g R _ _ _ _ C hg hC hs
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, h, hh, hlo_168⟩ := invariant_eq_prod_one_sub_sq g (2 * g + 6) ((4 * g + 3) + 2) R C hC hs le_rfl hd
  refine ⟨h, hh, fun n X _ U ρ ψ θ hρ h_le_1549 hU orbit_height => ?_⟩
  have com_102 : ∀ x, (C.map (ρ x)).theta_value_entry_nonvanishing := fun x => ((cl g R C hC).2.2.2.2 ℂ (ρ x)).1
  obtain ⟨y, hy₁, hy₂, -, hy⟩ := pf g (2 * g + 6) ((4 * g + 3) + 2) X continuousSubalgebra C.card_mul_error_le
    (fun x => C.map (ρ x)) (fun _ j => a j) (fun _ => 0) (by omega) (by omega) hd (fun x => ⟨com_102 x, rfl⟩)
    (fun j w => hρ (C.c j w)) (fun _ => continuous_const) fun _ => continuous_const
  have h_loc_20923 : ∀ x (φ f : (C.map (ρ x)).ring), φ.1 = shift (C.map (ρ x)) (2 * g + 6) (fun j => a j) →
      f.1 = (C.map (ρ x)).f (2 * g + 6 + 1) → QuadraticAlgebraPresentation φ f (y x) := fun x φ f hφ hf =>
    (hy x φ f hφ (hf.trans (shift_zero_eq_value _ _).symm) _).2 rfl
  have hyg : ∀ x, (y x).Num_100 := fun x => by
    obtain ⟨φ, hφ, -⟩ := cl.exists_subset_shift_of_norm_le (com_102 x) (k := 2 * g + 6) (by omega) fun j => a j
    obtain ⟨f, hf, -⟩ := cl.exists_subset_shift_of_norm_le (com_102 x) (k := 2 * g + 6 + 1) (by omega) 0
    exact hlo_168 (ρ x) φ f (y x) (h_le_1549 x) hφ (h_loc_20923 x φ f hφ (hf.trans (shift_zero_eq_value _ _)))
  refine exists_ring_maps_with_nilpotent_images n (2 * g + 6) (4 * g + 3) X U y ψ θ (by omega) (by omega) hU
    ((continuous_pi hy₁).prodMk (continuous_pi hy₂)) hyg fun σ hσ => ?_
  have hmm := fun N e C' hm hb => mm g (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => C.map (ρ x)) ∘ σ) C'
    (fun j => a j) (y ∘ σ) (by omega) hd hm hb fun s => ⟨com_102 _, hyg _, h_loc_20923 _⟩
  obtain ⟨⟨N, e, C', hm, hb, hψ, hθ⟩, h_loc_10794⟩ := orbit_height σ hσ
  constructor
  · obtain ⟨u, hu, hc, hn⟩ := hmm N e C' hm hb
    exact ⟨N, -e, u, hu, hc, by simpa using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, C', hm, hn⟩ := h_loc_10794 h₀
    obtain ⟨r, hr, -, wed_100, -⟩ := hm.2
    obtain ⟨u, hu, hc, hn'⟩ := hmm N 0 C' hm
      (not_coprime_triple_sequence_1 admissible_polynomial_family_estimate hg (wed_100 0 (mem_ball_self hr)).2 hn)
    exact ⟨N, u, by simpa using hu, hc, hn'.2 hn⟩

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
