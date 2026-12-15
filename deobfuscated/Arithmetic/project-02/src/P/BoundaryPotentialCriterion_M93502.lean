import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate




def positive_degree_bound (k : ℕ) : ℕ+ := ⟨(k + 1).factorial, Nat.factorial_pos _⟩

lemma eventually_dvd_hyperfilter_sequence (M : ℕ+) :
    ∀ᶠ k in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      (M : ℕ) ∣ (positive_degree_bound k : ℕ) := by
  apply Filter.hyperfilter_le_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop (M : ℕ)] with k hk
  exact Nat.dvd_factorial M.pos (by omega)

lemma boundary_potential_mono_of_dvd_1 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : InvariantBoundaryPotential β)
    {M N : ℕ+}
    (h : (M : ℕ) ∣ (N : ℕ)) : β M ⊆ β N := by
  obtain ⟨c, hc⟩ := h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0] at hc
    · exact h0
  have hN : N = M * c.toPNat hc0 := PNat.eq (by rw [PNat.mul_coe]; exact hc)
  rw [hN]
  exact hβ.mono _ _

theorem boundary_potential_criterion : uniqueness_condition_1 := by
  intro _ _ hLE h_loc_16342 hLP hSp X _ b _ ι _ U S hU hS
  classical
  by_contra hneg
  have key : ∀ N : ℕ+, ∃ (L : Type) (_ : Field L)
      (p : AlgebraicGeometry.Spec (CommRingCat.of L) ⟶ X) (β : ℕ+ → Set L),
      InvariantBoundaryPotential β ∧ ∀ i, ¬ local_value_condition p (β N) (U i) (S i) := by
    intro N
    by_contra h
    apply hneg
    refine ⟨N, fun L _ p β hβ => ?_⟩
    by_contra h'
    exact h ⟨L, inferInstance, p, β, hβ, fun i hi => h' ⟨i, hi⟩⟩
  choose L hF p β hβ hnb using key
  let _ : ∀ N, Field (L N) := hF
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let fac := positive_degree_bound
  obtain ⟨⟨Ω, _, ℓ, hℓ⟩, -⟩ := hLE 𝒰 (fun k => L (fac k))
  obtain ⟨O, hO, h_mem_1067⟩ :=
    h_loc_16342 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => β (fac k)) hℓ (fun k => hβ (fac k))
  have : CompactSpace X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace b
  obtain ⟨q, h_mem_2319, hqV⟩ := hLP X 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => p (fac k)) hℓ
  obtain ⟨y, hy, h_mem_1530⟩ := hSp X b Ω q O h_mem_1067
  obtain ⟨i, hi⟩ : ∃ i, y ∈ U i := by
    have : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp this
  have h_mem_1918 : combine_projector_height_bounds q ∈ U i := hy.mem_open (U i).isOpen hi
  have hf : ∀ f ∈ S i, ∀ᶠ k in (𝒰 : Filter ℕ),
      ∃ z ∈ β (fac k) (fac k), has_rational_function_value (p (fac k)) f z := by
    intro f bracket_cartan_lowering
    obtain ⟨z, h_mem_1253, hz⟩ := h_mem_1530 f ((hS i).2 f bracket_cartan_lowering y hi)
    obtain ⟨w, hw, hwv⟩ := hqV f z hz
    rw [← hw] at h_mem_1253
    obtain ⟨M, hM⟩ := (hO w).1 h_mem_1253
    filter_upwards [hM, hwv, eventually_dvd_hyperfilter_sequence M] with k h1 h2 h3
    exact ⟨w k, boundary_potential_mono_of_dvd_1 (hβ _) h3 h1, h2⟩
  have szp_100 : ∀ᶠ k in (𝒰 : Filter ℕ),
      ∀ f ∈ S i, ∃ z ∈ β (fac k) (fac k), has_rational_function_value (p (fac k)) f z :=
    (Filter.eventually_all_finite (hS i).1).2 hf
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := ((h_mem_2319 (U i) h_mem_1918).and szp_100).exists
  exact hnb (fac k) i ⟨val_151, valuation_condition_of_analytic_hypotheses⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
