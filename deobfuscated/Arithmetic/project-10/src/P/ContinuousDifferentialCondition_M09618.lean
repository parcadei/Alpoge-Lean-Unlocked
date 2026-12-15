module
public import P.ExistsAnnihilatorModPrincipal_M62182
public import P.PeriodLatticeCountable_M69414
public import P.CountableZerosOfFirstCoeffNeZero_M05935
public import P.ExistsCosetsFundamentalDomain_M02118
public import P.UltrafilterFdTendstoOrCusp_M14790
public import P.ContinuousOfUpperHalfPlaneDeriv_M68593

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm ENNReal

private lemma continuous_sl_smul (g : SL(2, ℤ)) : Continuous fun τ : ℍ => g • τ :=
  continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

private lemma countable_lattice_translate (L : PeriodPair) (x : ℂ) :
    {w : ℂ | x - w ∈ L.lattice}.Countable := by
  refine Set.Countable.mono ?_ ((period_lattice_countable L).image fun l => x - l)
  intro w hw
  exact ⟨x - w, hw, by ring⟩

theorem continuous_differential_condition_14 : derivative_continuity_condition_5 := by
  intro hE M f a c L hM hc ha hf hP
  have : NeZero M := ⟨by omega⟩
  obtain ⟨-, has_deriv_at_radial_eval, -, hlim⟩ := hE M f a hM hf
  have hΦ : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => integral_fourier_series a (ofComplex z))
      (2 * π * Complex.I * (f : ℍ → ℂ) τ) τ := by
    intro τ
    simpa using has_deriv_at_radial_eval 1 τ
  have hcont : Continuous (integral_fourier_series a) := continuous_of_upper_half_plane_deriv hΦ
  choose l hl using hlim
  have int_109 : {τ : ℍ | f τ = 0}.Countable := countable_zeros_of_first_coeff_ne_zero f a hf ha
  have : Fintype (SL(2, ℤ) ⧸ Gamma0 M) := Subgroup.fintypeQuotientOfFiniteIndex
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  refine ⟨(⋃ q : SL(2, ℤ) ⧸ Gamma0 M, {w | (c : ℂ) * l (q.out⁻¹) - w ∈ L.lattice}) ∪
    ⋃ z ∈ {τ : ℍ | f τ = 0}, {w | (c : ℂ) * integral_fourier_series a z - w ∈ L.lattice}, ?_, ?_⟩
  · exact (Set.countable_iUnion fun q => countable_lattice_translate L _).union
      (int_109.biUnion fun z _ => countable_lattice_translate L _)
  intro k w hw
  by_contra hcon
  obtain ⟨U, hSU, h_loc_20672⟩ := mem_closure_iff_ultrafilter.1 hw
  have hxw : Tendsto (fun x : ℂ => x) (U : Filter ℂ) (𝓝 w) := tendsto_id'.2 h_loc_20672
  have hwit : ∀ x ∈ {w | period_expansion_condition M a c L k w}, ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ),
      (∀ i, ρ i ∈ ModularGroup.fd) ∧ (∀ i, (c : ℂ) * integral_fourier_series a ((q i).out⁻¹ • ρ i) - x ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j :=
    fun x hx => exists_cosets_fundamental_domain hP hx
  choose! q ρ h_arg_14410 h_loc_14869 h_inj_81 using hwit
  have hq : ∀ i, ∃ q₀, ∀ᶠ x in (U : Filter ℂ), q x i = q₀ := by
    intro i
    obtain ⟨q₀, hq₀⟩ := (U.map fun x => q x i).eq_pure_of_finite
    refine ⟨q₀, ?_⟩
    have hmem : ({q₀} : Set _) ∈ U.map fun x => q x i := by
      rw [hq₀]
      exact Ultrafilter.mem_pure.2 rfl
    exact Ultrafilter.mem_map.1 hmem
  choose q₀ hq₀ using hq
  have hlo_168 : ∀ᶠ x in (U : Filter ℂ), x ∈ {w | period_expansion_condition M a c L k w} ∧ ∀ i, q x i = q₀ i :=
    (show ∀ᶠ x in (U : Filter ℂ), x ∈ {w | period_expansion_condition M a c L k w} from hSU).and
      (Filter.eventually_all.2 hq₀)
  have h_exists_191 : ∀ i, ∃ τ₀ : ℍ, Tendsto (fun x => ρ x i) (U : Filter ℂ) (𝓝 τ₀) := by
    intro i
    rcases ultrafilter_fd_tendsto_or_cusp U (ρ := fun x => ρ x i)
        (hlo_168.mono fun x hx => h_arg_14410 x hx.1 i) with h | h
    · exact h
    · exfalso
      have h1 : Tendsto (fun x => (c : ℂ) * integral_fourier_series a ((q₀ i).out⁻¹ • ρ x i) - x) (U : Filter ℂ)
          (𝓝 ((c : ℂ) * l (q₀ i).out⁻¹ - w)) :=
        (((hl _).comp h).const_mul _).sub hxw
      have h2 : (c : ℂ) * l (q₀ i).out⁻¹ - w ∈ (L.lattice : Set ℂ) :=
        L.isClosed_lattice.mem_of_tendsto h1 (hlo_168.mono fun x hx => by
          simpa [hx.2 i] using h_loc_14869 x hx.1 i)
      exact hcon (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨q₀ i, h2⟩)))
  choose τ₀ h_loc_6163 using h_exists_191
  have h_loc_18002 : ∀ i, Tendsto (fun x => (q x i).out⁻¹ • ρ x i) (U : Filter ℂ)
      (𝓝 ((q₀ i).out⁻¹ • τ₀ i)) := by
    intro i
    refine ((continuous_sl_smul _).continuousAt.tendsto.comp (h_loc_6163 i)).congr' ?_
    exact hlo_168.mono fun x hx => by simp [hx.2 i]
  have hlo_133 : ∀ i, (c : ℂ) * integral_fourier_series a ((q₀ i).out⁻¹ • τ₀ i) - w ∈ L.lattice := by
    intro i
    exact L.isClosed_lattice.mem_of_tendsto
      ((((hcont.tendsto _).comp (h_loc_18002 i)).const_mul (c : ℂ)).sub hxw)
      (hlo_168.mono fun x hx => h_loc_14869 x hx.1 i)
  refine hcon (Or.inr ⟨fun i => (q₀ i).out⁻¹ • τ₀ i, hlo_133, ?_⟩)
  intro i j γ hγ h_loc_11582
  by_cases hz : f ((q₀ j).out⁻¹ • τ₀ j) = 0
  · exact (hcon (Or.inl (Or.inr (Set.mem_biUnion (show _ ∈ {τ : ℍ | f τ = 0} from hz)
      (show w ∈ {w | (c : ℂ) * integral_fourier_series a _ - w ∈ L.lattice} from hlo_133 j))))).elim
  obtain ⟨V, hV, hinj⟩ := locally_injective_of_deriv_ne_zero hΦ
    (τ₀ := (q₀ j).out⁻¹ • τ₀ j)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero) hz)
  have h_loc_6794 : Tendsto (fun x => γ • ((q x i).out⁻¹ • ρ x i)) (U : Filter ℂ)
      (𝓝 ((q₀ j).out⁻¹ • τ₀ j)) := by
    have h_loc_11175 : γ • ((q₀ i).out⁻¹ • τ₀ i) = (q₀ j).out⁻¹ • τ₀ j := h_loc_11582
    have := (continuous_sl_smul γ).continuousAt.tendsto.comp (h_loc_18002 i)
    rw [h_loc_11175] at this
    exact this
  have hd : ∀ᶠ x in (U : Filter ℂ), (c : ℂ) * integral_fourier_series a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * integral_fourier_series a ((q x j).out⁻¹ • ρ x j) ∈ L.lattice := hlo_168.mono fun x hx => by
    have h1 := hP γ hγ ((q x i).out⁻¹ • ρ x i)
    have h2 := h_loc_14869 x hx.1 i
    have h3 := h_loc_14869 x hx.1 j
    have := L.lattice.sub_mem (L.lattice.add_mem h1 h2) h3
    convert this using 1
    ring
  have h_loc_15353 : Tendsto (fun x => (c : ℂ) * integral_fourier_series a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * integral_fourier_series a ((q x j).out⁻¹ • ρ x j)) (U : Filter ℂ) (𝓝 0) := by
    have := (((hcont.tendsto _).comp h_loc_6794).const_mul (c : ℂ)).sub
      (((hcont.tendsto _).comp (h_loc_18002 j)).const_mul (c : ℂ))
    simpa using this
  have h0 := eventually_zero_of_lattice_tendsto_zero L hd h_loc_15353
  obtain ⟨x, hx, h0x, h_ne_5, h_loc_652⟩ := (hlo_168.and (h0.and ((h_loc_6794.eventually_mem hV).and ((h_loc_18002 j).eventually_mem hV)))).exists
  have heq : γ • ((q x i).out⁻¹ • ρ x i) = (q x j).out⁻¹ • ρ x j :=
    hinj h_ne_5 h_loc_652 (mul_left_cancel₀ hc0 (sub_eq_zero.1 h0x))
  exact h_inj_81 x hx.1 i j γ hγ heq

end Corollaries_1
