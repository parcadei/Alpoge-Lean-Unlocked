module
public import P.AuxiliarySizeBounds_M77306
public import P.InvariantPairApproximation_M30483
public import P.FiniteUnionLeSum_M19182
public import P.ExistsResidueCoordinateApproximation_M13903
public import P.UniformBasisCoordinates_M00621
public import P.UniformizationOfBasisResidues_M89008
public import P.BasisResidueIndependence_M70171
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsUniformTraceBound_M17797
public import P.EventFunctionalMono_M01722
public import P.ObservableRelationPrimePowerZeroOne_M72875

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.IntegralBasisPrimeParameters.GaloisEmbeddings_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1 com_125.Field.IntegralBasisPrimeParameters

namespace WittAuxiliaryPolynomial

theorem uniform_comp_injective {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Fintype A] {E : characteristic_locus → ι → A} (hE : siegel_uniformization_1 E) {f : κ → ι}
    (hf : Function.Injective f) : siegel_uniformization_1 (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → A) →+ (κ → A) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  exact hE.comp (prime_condition_of_surjective φ hφ)

theorem uniformization_instance_congr {Γ : Type} {i₁ i₂ : Fintype Γ} {E : characteristic_locus → Γ} (h : @siegel_uniformization_1 Γ i₁ E) : @siegel_uniformization_1 Γ i₂ E := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact h

theorem uniform_const_of_unique {κ A : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ) (hk : ∀ k, k = k₀)
    [AddCommGroup A] [Fintype A] {X : characteristic_locus → A} (hX : siegel_uniformization_1 X) : siegel_uniformization_1 (fun o (_ : κ) => X o) := by
  let φ : A →+ (κ → A) := { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => ⟨y k₀, funext fun k => by
    show y k₀ = y k
    rw [← hk k]⟩
  exact hX.comp (prime_condition_of_surjective φ hφ)

def block_coordinate_hom (n : ℕ) (form_nonneg_of_mem : 0 < n) (T A : Type) [CommRing A] (s : A) :
    ((Fin n × T) ⊕ T → A) →+ (Fin n × T → A) where
  toFun x p := if (p.1 : ℕ) = 0 then x (Sum.inr p.2) + s * x (Sum.inl (⟨0, form_nonneg_of_mem⟩, p.2))
    else x (Sum.inl (⟨(p.1 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩, p.2))
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> ring

theorem shift_coordinate_zero {n : ℕ} (form_nonneg_of_mem : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (τ : T) : block_coordinate_hom n form_nonneg_of_mem T A s x (⟨0, form_nonneg_of_mem⟩, τ) = x (Sum.inr τ) + s * x (Sum.inl (⟨0, form_nonneg_of_mem⟩, τ)) := by
  simp [block_coordinate_hom]

theorem shift_coordinate_pos {n : ℕ} (form_nonneg_of_mem : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (k : Fin n) (τ : T) (hk : (k : ℕ) ≠ 0) :
    block_coordinate_hom n form_nonneg_of_mem T A s x (k, τ) = x (Sum.inl (⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩, τ)) := by
  simp [block_coordinate_hom, hk]

theorem modular_map_surjective (n : ℕ) (form_nonneg_of_mem : 0 < n) (T A : Type) [CommRing A] (s : A) :
    Function.Surjective (block_coordinate_hom n form_nonneg_of_mem T A s) := by
  intro y
  refine ⟨Sum.elim (fun q => if h : (q.1 : ℕ) + 1 < n then y (⟨(q.1 : ℕ) + 1, h⟩, q.2) else 0)
    (fun τ => y (⟨0, form_nonneg_of_mem⟩, τ) - s * (if h : 0 + 1 < n then y (⟨0 + 1, h⟩, τ) else 0)), funext fun p => ?_⟩
  obtain ⟨k, τ⟩ := p
  by_cases h0 : (k : ℕ) = 0
  · have hk : k = ⟨0, form_nonneg_of_mem⟩ := Fin.ext h0
    subst hk
    rw [shift_coordinate_zero]
    simp
  · rw [shift_coordinate_pos form_nonneg_of_mem s _ k τ h0]
    have h1 : (k : ℕ) - 1 + 1 < n := by omega
    simp only [Sum.elim_inl, Fin.val_mk, dif_pos h1]
    exact congrArg y (Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl)

theorem combined_error_bound {d N m B Q u N₀ τ : ℝ} (hd : 0 ≤ d) (hN : 3 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (h_loc_7348 : Q ≤ B) (hBN : B ≤ N₀) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * m / N₀ + (d * (2 * N * m / B + N / u) + d / u) ≤ τ / 4 := by
  have lie_103 : 0 ≤ N := by linarith
  have h_ne_zero_861 : 0 ≤ d * m / Q := by positivity
  have h_loc_10578 : 0 ≤ d / u := by positivity
  have h_loc_21736 : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have h2' : 8 * N * (d / u) ≤ τ := by
    rw [show 8 * N * (d / u) = 8 * N * d / u by ring]
    exact h2
  have e1 : d * m / N₀ ≤ d * m / Q :=
    div_le_div_of_nonneg_left (by positivity) hQ (h_loc_7348.trans hBN)
  have e2 : d * (2 * N * m / B) ≤ 2 * N * (d * m / Q) := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show 2 * N * (d * m / Q) = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ h_loc_7348
  have spe_100 : d * (N / u) = N * (d / u) := by ring
  have shifted_commutator_sandwich_eq_zero := mul_nonneg (sub_nonneg.2 hN) h_ne_zero_861
  have mul_106 := mul_nonneg (sub_nonneg.2 hN) h_loc_10578
  rw [mul_add, spe_100]
  nlinarith

theorem scaled_ratio_le_quarter {d N m Q M τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (h_le_1633 : Q ≤ M)
    (h1 : 4 * N * d * m / Q ≤ τ / 8) : d * m / M ≤ τ / 4 := by
  have h_ne_zero_861 : 0 ≤ d * m / Q := by positivity
  have h_loc_21736 : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have e1 : d * m / M ≤ d * m / Q := div_le_div_of_nonneg_left (by positivity) hQ h_le_1633
  have shifted_commutator_sandwich_eq_zero := mul_nonneg (sub_nonneg.2 hN) h_ne_zero_861
  nlinarith

theorem le_upper_scale {d N x Q τ : ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hx : 0 ≤ x) (hQ : 0 < Q) (hτ : τ ≤ 1)
    (h1 : 4 * N * d * x / Q ≤ τ / 8) : x ≤ Q := by
  have h_loc_21736 : 4 * N * d * (x / Q) ≤ τ / 8 := by
    rw [show 4 * N * d * (x / Q) = 4 * N * d * x / Q by ring]
    exact h1
  have h_ne_zero_861 : 0 ≤ x / Q := by positivity
  have h_loc_1758 : 1 ≤ N * d := by nlinarith
  have hle : x / Q ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 h_loc_1758) h_ne_zero_861]
  rwa [div_le_one hQ] at hle

theorem tau_le_one_1 (sc : RationalUltrascale) : sc.τ ≤ 1 := by
  have hT : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.ramification_index_pos.le hT.le
  have h1 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one hT]
    have h2 : 1 / sc.T ≤ 1 := by
      rw [div_le_one hT]
      linarith [sc.hundred_le_thirtieth_power]
    linarith [sc.linear_count_le_log_cube, sc.hundred_le_thirtieth_power]
  exact sc.tau_eq_1.trans (pow_le_one₀ h0 h1)

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem conjugacy_level_le_bound : (G.is_conjugate_at_level : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.prime_weight_2 := G.one_le_value
  have hq : (0 : ℝ) ≤ G.is_conjugate_at_level := Nat.cast_nonneg _
  calc (G.is_conjugate_at_level : ℝ) = 1 * 1 * G.is_conjugate_at_level := by ring
    _ ≤ c ^ 4 * G.prime_weight_2 * G.is_conjugate_at_level := by gcongr
    _ ≤ G.B₀ := G.scaled_prime_power_le

theorem base_le_modulus_pow_mul (a : ℕ) : G.B₀ ≤ (G.q₀ : ℕ) ^ a * G.B₀ :=
  Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem tail_coordinates_uniform_and_local (form_nonneg_of_mem : 0 < G.n) :
    siegel_uniformization_1 (G.X 0) ∧ Indep (G.X 0) (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, form_nonneg_of_mem⟩} => G.X j ω), G.Z ω)) ∧
      Loc (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, form_nonneg_of_mem⟩} => G.X j ω), G.Z ω)) := by
  classical
  have hW := FiniteMeasureModels.siegel_uniformization_comp_equiv G.eventually_norm_sub_fderiv_le_second_variable ((Equiv.prodCongr (Equiv.piSplitAt (⟨0, form_nonneg_of_mem⟩ : Fin G.n)
    (fun k : Fin G.n => mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k : ℕ) - 1)) * G.B₀)))
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  obtain ⟨hX, -, hI⟩ := (uniform_pair_iff (E := G.X 0) (E' := fun ω =>
    ((fun j : {j : Fin G.n // j ≠ ⟨0, form_nonneg_of_mem⟩} => G.X j ω),
      (G.Z ω, G.R ω, fun j : Fin G.N => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω))))).1 hW
  have hf : observable_relation (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, form_nonneg_of_mem⟩} => G.X j ω), G.Z ω)) (fun ω =>
      ((fun j : {j : Fin G.n // j ≠ ⟨0, form_nonneg_of_mem⟩} => G.X j ω),
        (G.Z ω, G.R ω, fun j : Fin G.N => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω)))) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    exact Prod.ext h1 h2
  exact ⟨hX, hI.mono (fun _ _ h => h) hf, Loc.smooth_curve_pair_function hI.2.1 hf⟩

end WittAuxiliaryPolynomial

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem auxiliary_size_estimate_1 (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {sc : RationalUltrascale} (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) {c : ℕ} {g : FiniteSetWithZeroAndFinset}
    {p₀ : PadicComplexValuation L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (hF : G.AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (form_nonneg_of_mem : 0 < G.n) :
    ∀ P ∈ sc.ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n (sc.τ / 4) E (fun α : Fin G.n => G.exi_138 α) := by
  classical
  intro P hP
  have hP' : P ∈ w.GermExpressionBound := hF.log_terms_le_fractional_powers.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hQ : (0 : ℝ) < G.is_conjugate_at_level := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_loc_7348 := WittAuxiliaryPolynomial.conjugacy_level_le_bound G
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    haveI := (w.is_transcendence_basis_sum_elim 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hh : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.is_conjugate_at_level : ℝ) ≤
      sc.τ / 8 := by
    rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
    exact hF.exists_uniform_witt_lifts P hP
  have hN1 : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
  have h_loc_17958 : (P : ℕ) ^ sc.n ≤ G.is_conjugate_at_level := by
    have h := WittAuxiliaryPolynomial.le_upper_scale exists_normalized_moment_derivative hN1 (Nat.cast_nonneg _) hQ (WittAuxiliaryPolynomial.tau_le_one_1 sc) hh
    exact_mod_cast h
  have h_loc_7644 : G.is_conjugate_at_level ≤ G.B₀ := by exact_mod_cast h_loc_7348
  have hrd : ∀ x : 𝓞 L, w.pow_100 P sc.n x = w.prime_power_reduction P hP' sc.n x := fun x => by
    simp only [FlatUltrafilterModel.pow_100, dif_pos hP']
    rfl
  rcases Nat.lt_or_ge G.n 2 with hn1 | hn2
  ·
    have h_loc_14038 : (P : ℕ) ^ sc.n ≤ G.M 0 := h_loc_17958.trans (h_loc_7644.trans (WittAuxiliaryPolynomial.base_le_modulus_pow_mul G _))
    have h_loc_10578 := G.uniform_basis_coordinates (Nat.zero_le G.n)
    have hUc : siegel_uniformization_1 fun o (_ : Fin G.n) => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o) :=
      WittAuxiliaryPolynomial.uniform_const_of_unique ⟨0, form_nonneg_of_mem⟩ (fun k => Fin.ext (by have := k.2; simp only [Fin.val_mk]; omega)) h_loc_10578
    obtain ⟨E, h_loc_22855, h_loc_18923⟩ := w.large_modulus_coordinate_estimate hP' sc.n (q := fun _ : Fin G.n => G.M 0) (G.M 0) h_loc_14038
      (fun _ => le_rfl) (fun _ o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)) hUc
    refine ⟨E, h_loc_22855, fun α τ' => ?_⟩
    have hα : (α : ℕ) = 0 := by have := α.2; omega
    have wed_100 : ∀ o, exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)) = G.exi_138 α o := fun o => by
      rw [hα]
      exact congrFun (G.reconstruct_basis_coordinates_mod (Nat.zero_le G.n)) o
    have hM : (G.is_conjugate_at_level : ℝ) ≤ (G.M 0 : ℕ) := by exact_mod_cast h_loc_7644.trans (WittAuxiliaryPolynomial.base_le_modulus_pow_mul G _)
    calc thi_100 (fun o => E (α, τ') o ≠ w.pow_100 P sc.n (τ' • G.exi_138 α o))
        = thi_100 (fun o => E (α, τ') o ≠ w.pow_100 P sc.n (τ' • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)))) :=
          congrArg thi_100 (funext fun o => by rw [wed_100 o])
      _ ≤ _ := h_loc_18923 α τ'
      _ ≤ sc.τ / 4 := WittAuxiliaryPolynomial.scaled_ratio_le_quarter (by positivity) hN1 (by positivity) hQ hM hh
  ·
    obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ sc.n), ρ = w.prime_power_reduction P hP' sc.n := ⟨_, rfl⟩
    have h_loc_23102 : ∀ x : 𝓞 L, w.pow_100 P sc.n x = ρ x := fun x => by rw [hρ]; exact hrd x
    obtain ⟨E₀, h_loc_16118, hpr⟩ := G.exists_residue_coordinate_approximation (Nat.zero_le G.n) ((P : ℕ) ^ sc.n)
    have hU := WittAuxiliaryPolynomial.uniform_comp_injective h_loc_16118 (Fin.succ_injective G.n)
    have outside_exceptional_primes := prime_power_basis_representation (w.prime_power_window_2 P hP') ρ (w.is_transcendence_basis_sum_elim 1) hU
    obtain ⟨hX, hXZ, int_109⟩ := WittAuxiliaryPolynomial.tail_coordinates_uniform_and_local G form_nonneg_of_mem
    have h_loc_15795 : (P : ℕ) ^ sc.n ≤ (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ :=
      h_loc_17958.trans (h_loc_7644.trans (WittAuxiliaryPolynomial.base_le_modulus_pow_mul G _))
    have ht : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L), observable_relation (fun ω => conjugate_residue_map ρ β.2 (G.exi_138 ((β.1 : ℕ) + 1) ω))
        (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, form_nonneg_of_mem⟩} => G.X j ω), G.Z ω)) := by
      intro β ω ω' h
      have hX1 := congrArg Prod.fst h
      have map_zeta_ratio := congrArg Prod.snd h
      have hb := G.observable_tail_relation (k := (β.1 : ℕ) + 1) (by have := β.1.2; omega)
      have hb' := hb ω ω' (Prod.ext (funext fun j => congrFun hX1 ⟨j.1, fun he => by
        have h1 := j.2
        have h2 := congrArg Fin.val he
        simp only [Fin.val_mk] at h2
        omega⟩) map_zeta_ratio)
      exact congrArg (conjugate_residue_map ρ β.2) hb'
    obtain ⟨E', h_loc_19829, h_arg_2682, h_loc_10753⟩ := basis_residue_independence int_109 h_loc_15795 (w.is_transcendence_basis_sum_elim 1) (conjugate_residue_map ρ)
      (conjugate_residue_matrix_bijective (w.prime_power_window_2 P hP') ρ (w.is_transcendence_basis_sum_elim 1)) hX hXZ ht
      (E := fun β o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (conjugate_residue_map ρ) (E₀ o β.1.succ) β.2) (by convert outside_exceptional_primes)
    have h_loc_5424 : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L),
        thi_100 (fun o => E' (Sum.inl β) o ≠ conjugate_residue_map ρ β.2 (G.exi_138 ((β.1 : ℕ) + 1) o)) ≤
          (Fintype.card w.D : ℝ) * (2 * ((G.n : ℝ) + 1) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / G.B₀ +
            ((G.n : ℝ) + 1) / G.u) := by
      intro β
      refine le_trans (h_arg_2682 β) (le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun o ho =>
        ⟨β.1.succ, by simp, fun heq => ho ?_⟩) hpr)
      show real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (conjugate_residue_map ρ) (E₀ o β.1.succ) β.2 = conjugate_residue_map ρ β.2 (G.exi_138 ((β.1 : ℕ) + 1) o)
      rw [heq, linear_map_basis_coordinates_mod]
      simp [IntegralBasisPrimeParameters.integral_coordinate_family]
    have size_le_theta_pow : (3 : ℝ) ≤ (G.n : ℝ) + 1 := by
      have : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
      linarith
    have hBN : (G.B₀ : ℝ) ≤ (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by
      exact_mod_cast WittAuxiliaryPolynomial.base_le_modulus_pow_mul G _
    have htop := WittAuxiliaryPolynomial.combined_error_bound (by positivity) size_le_theta_pow (by positivity) hQ hu h_loc_7348 hBN hh hF.residue_condition
    refine ⟨fun p o => WittAuxiliaryPolynomial.block_coordinate_hom G.n form_nonneg_of_mem (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
      (fun i => E' i o) p, ?_, fun α τ' => ?_⟩
    · refine WittAuxiliaryPolynomial.uniformization_instance_congr (h_loc_19829.comp (prime_condition_of_surjective _
        (WittAuxiliaryPolynomial.modular_map_surjective G.n form_nonneg_of_mem (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n)))))
    · have h_ne_zero_861 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) /
          (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by positivity
      have h_loc_10578 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
      by_cases h0 : (α : ℕ) = 0
      · have hα : α = ⟨0, form_nonneg_of_mem⟩ := Fin.ext h0
        subst hα
        refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono (B := fun o =>
          E' (Sum.inr τ') o ≠ conjugate_residue_map ρ τ' (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (G.X 0 o)) ∨
            (E' (Sum.inl (⟨0, form_nonneg_of_mem⟩, τ')) o ≠ conjugate_residue_map ρ τ' (G.exi_138 (0 + 1) o) ∨
              G.exi_138 0 o ≠ exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (G.X 0 o) + (G.s : 𝓞 L) * G.exi_138 (0 + 1) o)) fun o ho => ?_)
          ((Ari_102.PrimeLocalAnalysis.ModularMeasure_3.measure_or_le
            (le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun o h => ⟨τ', h⟩) h_loc_10753)
            (Ari_102.PrimeLocalAnalysis.ModularMeasure_3.measure_or_le (h_loc_5424 (⟨0, form_nonneg_of_mem⟩, τ')) (G.minor_average_bound form_nonneg_of_mem))).trans htop)
        by_contra hno
        push_neg at hno
        obtain ⟨h1, h2, h3⟩ := hno
        apply ho
        show WittAuxiliaryPolynomial.block_coordinate_hom G.n form_nonneg_of_mem (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (⟨0, form_nonneg_of_mem⟩, τ') = w.pow_100 P sc.n (τ' • G.exi_138 0 o)
        rw [WittAuxiliaryPolynomial.shift_coordinate_zero, h1, h2, h_loc_23102, h3, ← conjugate_residue_map_apply]
        simp only [map_add, map_mul, map_natCast]
      · have val_151 : (α : ℕ) - 1 < G.n := lt_of_le_of_lt (Nat.sub_le _ _) α.2
        refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono (B := fun o =>
          E' (Sum.inl (⟨(α : ℕ) - 1, val_151⟩, τ')) o ≠
            conjugate_residue_map ρ τ' (G.exi_138 (((⟨(α : ℕ) - 1, val_151⟩ : Fin G.n) : ℕ) + 1) o)) fun o ho eva_108 => ho ?_)
          ((h_loc_5424 (⟨(α : ℕ) - 1, val_151⟩, τ')).trans (by linarith))
        show WittAuxiliaryPolynomial.block_coordinate_hom G.n form_nonneg_of_mem (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (α, τ') = w.pow_100 P sc.n (τ' • G.exi_138 α o)
        rw [WittAuxiliaryPolynomial.shift_coordinate_pos form_nonneg_of_mem _ _ α τ' h0, eva_108, h_loc_23102, conjugate_residue_map_apply]
        have hs : (α : ℕ) - 1 + 1 = α := by omega
        simp only [Fin.val_mk, hs]

end com_125.Field.IntegralBasisPrimeParameters.GaloisEmbeddings_2
