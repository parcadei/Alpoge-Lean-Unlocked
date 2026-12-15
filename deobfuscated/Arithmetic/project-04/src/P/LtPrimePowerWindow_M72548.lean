module
public import P.AbsoluteValueExtensionLaws_M72557
public import P.RadialDerivationBasisFormula_M09782
public import P.MajorantIterateMono_M67700
public import P.BoundedOfLift_M53395

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness.is_integral_at_place ProperIntegralVariety

section Bounds
variable {G : ℕ → ℕ}

private theorem lt_prime_power_window (hG : Num_100 G) (b : ℕ) : b < G b := by
  have := (Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b)
  omega

private theorem add_le_iterate_window (hG : Num_100 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := lt_prime_power_window hG (G^[i] b)
    omega

private theorem growth_iterate_monotone (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans ((Nat.le_add_right _ _).trans (add_le_iterate_window hG m b')))

end Bounds

private theorem alg_of_size_mono {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R}
    (hx : Alg_102 g y x) (h : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem integrality_at_place : is_integral_at_place := by
  intro hDF h_loc_5254 hFE G G' blo_104 hL g k _ _ V q s 𝒜 aev_100 K D φ κ h i hsize has_deriv_at_radial_eval hU hK hκ hD hh O hO
  have hG : Num_100 G := blo_104.1
  obtain ⟨I, d, u, hd, ⟨c, h_mem_1318, hc⟩, hu, wed_100⟩ :=
    hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • plucker_coordinates 𝒜.τ) κ h O hU (𝒜.exists_derivation_test_family i) hK hκ hD hh.1 hO
  let y : Fin V.dim → V.K := 𝒜.t i ∘ I
  let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
  have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
  have complex_function_pairing : κ⁻¹ * φ = c * exists_section_derivative_matrix (fun j => aev_100 j) y :=
    radial_derivation_basis_formula hFE (h_loc_5254 k V) aev_100 has_deriv_at_radial_eval hc
  have h_loc_8506 : κ ≠ 0 := by
    obtain ⟨x, hx⟩ := hU
    exact (div_ne_zero_iff.1 (hκ x hx).1).1
  have h_le_170 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_loc_7048 : c * exists_section_derivative_matrix (fun j => aev_100 j) y ≠ 0 := complex_function_pairing ▸ mul_ne_zero (inv_ne_zero h_loc_8506) h_le_170
  have hc0 : c ≠ 0 := left_ne_zero_of_mul h_loc_7048
  have h_loc_16021 : exists_section_derivative_matrix (fun j => aev_100 j) y ≠ 0 := right_ne_zero_of_mul h_loc_7048
  have h_loc_24144 : κ / φ * exists_section_derivative_matrix (fun j => aev_100 j) y = c⁻¹ := by
    have hφ : φ = κ * (c * exists_section_derivative_matrix (fun j => aev_100 j) y) := by
      rw [← complex_function_pairing, ← mul_assoc, mul_inv_cancel₀ h_loc_8506, one_mul]
    rw [hφ]
    field_simp
  have hvc : 1 ≤ O.valuation c⁻¹ := by
    have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 h_mem_1318
    calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1
  have h_loc_2026 : exists_section_derivative_matrix d' u = exists_section_derivative_matrix (fun j => aev_100 j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
    section_derivative_matrix_congr_1 has_deriv_at_radial_eval d' u
  have hjm : exists_section_derivative_matrix (fun j => aev_100 j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
    dual_derivation_matrix_identity has_deriv_at_radial_eval d' hd'
  have h_loc_2086 : exists_section_derivative_matrix d' u = exists_section_derivative_matrix d u := rfl
  rw [h_loc_2086] at h_loc_2026
  have key : κ / φ * h * (Matrix.of fun a j => aev_100 j (u a) / u a).det =
      (h * exists_section_derivative_matrix d u / ∏ a, u a) * c⁻¹ := by
    rw [det_log_derivative_matrix, ← h_loc_24144]
    linear_combination (-(κ / φ * h * exists_section_derivative_matrix (fun j => aev_100 j) u / ∏ a, u a)) * hjm +
      (-(h / (∏ a, u a) * (κ / φ * exists_section_derivative_matrix (fun j => aev_100 j) y))) * h_loc_2026
  have hdim : V.dim ≤ g := by
    have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    have := hsize.1
    omega
  have h_loc_18270 : G^[G^[99] g] g ≤ G' g := by simpa only [Function.iterate_one, jump_1] using blo_104.2 g
  have h_loc_21002 : g + 6 ≤ G^[99] g := (by omega : g + 6 ≤ g + 99).trans (add_le_iterate_window hG 99 g)
  have hle : ∀ m, m ≤ g + 6 → G^[m] g ≤ G' g := fun m hm =>
    (growth_iterate_monotone hG (hm.trans h_loc_21002) le_rfl).trans h_loc_18270
  refine ⟨u, fun a => ?_, ?_⟩
  · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
    · rw [hl]
      exact alg_of_size_mono (hsize.2 i l) ((add_le_iterate_window hG 0 g).trans (hle 0 (by omega)))
    · rw [hl]
      have h_loc_16134 : ∀ l j, Alg_102 (G^[6] g) 𝒜.τ (d' l (𝒜.τ j)) :=
        radial_contraction_basis_estimate hG hL 𝒜.independent hdim has_deriv_at_radial_eval (fun a => hsize.2 i (I a)) d' hd'
      have log_height_le_of_size_bound := derivation_family_size_bound hG hL 𝒜.independent
        (hdim.trans ((Nat.le_add_right _ _).trans (add_le_iterate_window hG 6 g))) d' h_loc_16134
        (alg_of_size_mono hh.2 ((Nat.le_add_right _ _).trans (add_le_iterate_window hG 6 g))) L
      rw [← Function.iterate_add_apply] at log_height_le_of_size_bound
      exact alg_of_size_mono log_height_le_of_size_bound (hle _ (by omega))
  · rw [key, map_mul]
    exact one_le_mul wed_100 hvc

end w_arith.MonotoneChainCompleteness
