import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.Core.ContinuousPushforward_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X]

private lemma differentiable_point_germ_congr_2 {Y : Type} [TopologicalSpace Y] {m : ℕ} {W : BoundaryClosedFlags Y m} {f g : Y → ℂ} (hf : W.DifferentiablePointGerm f)
    (h : ∀ y ∈ W.Ω, f y = g y) : W.DifferentiablePointGerm g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h _ (hσ.2.2 ξ hξ).1).symm

theorem local_taylor_cover_bound (hl : EquivariantRadialContraction) (hT : local_taylor_congruence) {n r : ℕ} {X' : Type} [TopologicalSpace X']
    {U V : BoundaryClosedFlags X (n + 1)} {J : X → ℂ} (hU : U.radial_contraction_and_connected) (hUV : U.has_unit_multiplier V J) (x : Fin r → X)
    (hxU : ∀ i, x i ∈ U.Ω) (π : X' → X) (d μ : ℕ) (hπ : U.Isc_100 π d) {L : X → ℝ} (hL : U.IsMeromorphicUnitAtCusp L)
    {φ : X' → ℝ} (hφ : (V.pull π).IsMeromorphicUnitAtCusp φ)
    (hB : ∀ f ∈ (U.pull π).derivation_coordinate_valuation (L ∘ π), (∀ i z, π z = x i → (U.pull π).regular_at_point f z μ) →
      ∃ C : ℝ, ∀ w ∈ π ⁻¹' V.Ω, ‖f w‖ ^ 2 ≤ C * Real.exp (φ w)) :
    dim ((U.pull π).derivation_coordinate_valuation (L ∘ π)) ≤ dim ((V.pull π).derivation_coordinate_valuation φ) + r * (d * (μ + n).choose (n + 1)) := by
  classical
  have h_loc_857 := hl.cover (n + 1) X X' U π d hU.1 hπ
  have hU' : (U.pull π).radial_contraction_condition := h_loc_857.1
  have h_loc_10279 : (U.pull π).IsMeromorphicUnitAtCusp (L ∘ π) := h_loc_857.2.2.2.2.2.1 L hL
  have hLc : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) :=
    ((hl.germ_control_of_bounded_norm (n + 1) X' (U.pull π) hU').2.2.2.2.2.2.2.2 _ h_loc_10279).1
  obtain ⟨h_loc_14454, -, -, h_loc_22205⟩ := hl.change (n + 1) X U V J hU hUV
  obtain ⟨h_loc_16125, h_loc_22819, -, -, hφc⟩ := h_loc_22205 X' π d hπ
  obtain ⟨-, ring_hom_ext_of_surjective_mod, -, h_loc_20137⟩ := hφc (L ∘ π) hLc
  have hV' : (V.pull π).radial_contraction_condition := (hl.cover (n + 1) X X' V π d h_loc_14454.1 h_loc_16125).1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, h_mem_2487, _⟩, _⟩ := hUV
    rw [h_mem_2487]; exact fun w hw => hw.1
  set A := Submodule.span ℂ ((U.pull π).derivation_coordinate_valuation (L ∘ π)) with h_arg_14139
  set B := Submodule.span ℂ ((V.pull π).derivation_coordinate_valuation φ) with h_arg_4920
  have h_loc_17796 : (A : Set (X' → ℂ)) = (U.pull π).derivation_coordinate_valuation (L ∘ π) :=
    (hl.mass (n + 1) X' (U.pull π) hU').2.2.1 _
  have h_loc_13898 : Module.Finite ℂ A := ((hl.module_condition (n + 1) X' (U.pull π) hU').2 _ h_loc_10279).2.1
  have h_finite_40 : Module.Finite ℂ B := ((hl.module_condition (n + 1) X' (V.pull π) hV').2 _ hφ).2.1
  have h_iff_13 : ∀ f : A, (f : X' → ℂ) ∈ (U.pull π).derivation_coordinate_valuation (L ∘ π) := fun f => by
    rw [← h_loc_17796]; exact f.2
  let R : (X' → ℂ) →ₗ[ℂ] (X' → ℂ) :=
    { toFun := fun f => (π ⁻¹' V.Ω).indicator f
      map_add' := fun f g => by
        ext w; simp only [Set.indicator_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c f => by
        ext w; simp only [Set.indicator_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hR : ∀ f w, R f w = (π ⁻¹' V.Ω).indicator f w := fun _ _ => rfl
  have h_loc_20519 : ∀ f, (U.pull π).DifferentiablePointGerm f → (V.pull π).DifferentiablePointGerm (R f) := fun f hf =>
    differentiable_point_germ_congr_2 (h_loc_22819 f hf) fun y hy => (Set.indicator_of_mem (s := π ⁻¹' V.Ω) hy f).symm
  have h_mem_243 : ∀ f, ∀ w ∉ (V.pull π).Ω, R f w = 0 := fun f w hw => by
    exact Set.indicator_of_notMem (s := π ⁻¹' V.Ω) hw f
  let differential_height_family_condition := R ∘ₗ A.subtype
  have hrange : LinearMap.range differential_height_family_condition = Submodule.span ℂ ((V.pull π).derivation_coordinate_valuation (L ∘ π)) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      apply Submodule.subset_span
      obtain ⟨hfh, -, C, hC⟩ := h_iff_13 f
      refine ⟨h_loc_20519 _ hfh, h_mem_243 _, C, fun w hw => ?_⟩
      simp only [differential_height_family_condition, LinearMap.comp_apply, Submodule.subtype_apply, hR]
      rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
      exact hC w (hVU hw)
    · rw [Submodule.span_le]
      intro g hg
      obtain ⟨f, hf, hfg⟩ := ring_hom_ext_of_surjective_mod g hg
      refine ⟨⟨f, by rw [← SetLike.mem_coe, h_loc_17796]; exact hf⟩, ?_⟩
      ext w
      simp only [differential_height_family_condition, LinearMap.comp_apply, Submodule.subtype_apply, hR, Set.indicator_apply]
      split_ifs with hw
      · exact hfg hw
      · exact (hg.2.1 w hw).symm
  have hinj : Function.Injective differential_height_family_condition := by
    have h1 := LinearMap.finrank_range_add_finrank_ker differential_height_family_condition
    rw [hrange] at h1
    have h2 : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).derivation_coordinate_valuation (L ∘ π))) = Module.finrank ℂ A := h_loc_20137
    rw [h2] at h1
    have h3 : Module.finrank ℂ (LinearMap.ker differential_height_family_condition) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp h3
  have hfin : ∀ i, (π ⁻¹' {x i}).Finite := fun i => Set.finite_of_encard_eq_coe (hπ.2 (x i) (hxU i))
  have hcard : ∀ i, Nat.card (π ⁻¹' {x i}) = d := fun i => by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hπ.2 (x i) (hxU i)]; rfl
  have : ∀ i, Finite (π ⁻¹' {x i}) := fun i => (hfin i).to_subtype
  let I := Σ i : Fin r, (π ⁻¹' {x i})
  have : Fintype I := Fintype.ofFinite I
  have h_mem_455 : ∀ f ∈ A, (U.pull π).DifferentiablePointGerm f := fun f hf => by
    rw [← SetLike.mem_coe, h_loc_17796] at hf; exact hf.1
  have h_loc_14253 : ∀ p : I, ∃ l : A →ₗ[ℂ] (Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ),
      ∀ f, l f = 0 → (U.pull π).regular_at_point f.1 p.2.1 μ := by
    rintro ⟨i, z, hz⟩
    have h_mem_1646 : z ∈ (U.pull π).Ω := by
      show π z ∈ U.Ω
      rw [show π z = x i from hz]; exact hxU i
    exact (hT (n + 1) μ X' (U.pull π) hU' z h_mem_1646).2.2 A h_mem_455
  choose l hlv using h_loc_14253
  let Φ : A →ₗ[ℂ] (I → Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ) := LinearMap.pi l
  let K := LinearMap.ker Φ
  let T := differential_height_family_condition ∘ₗ K.subtype
  have h_inj_39 : Function.Injective T := hinj.comp Subtype.val_injective
  have h_loc_17789 : LinearMap.range T ≤ B := by
    rintro _ ⟨f, rfl⟩
    apply Submodule.subset_span
    have eq_zero_of_rat_mul_integral : ∀ p, l p f.1 = 0 := fun p => by
      have := congrFun (LinearMap.mem_ker.mp f.2) p
      simpa [Φ] using this
    have h_mem_816 : ∀ i z, π z = x i → (U.pull π).regular_at_point (f.1 : X' → ℂ) z μ := fun i z hz =>
      hlv ⟨i, z, hz⟩ f.1 (eq_zero_of_rat_mul_integral _)
    obtain ⟨C, hC⟩ := hB _ (h_iff_13 f.1) h_mem_816
    refine ⟨h_loc_20519 _ (h_iff_13 f.1).1, h_mem_243 _, C, fun w hw => ?_⟩
    simp only [T, differential_height_family_condition, LinearMap.comp_apply, Submodule.subtype_apply, hR]
    rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
    exact hC w hw
  have hK : Module.finrank ℂ K ≤ Module.finrank ℂ B := by
    rw [← LinearMap.finrank_range_of_inj h_inj_39]
    exact Submodule.finrank_mono h_loc_17789
  have hΦ : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * (μ + n).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_eq_nat_card, Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show μ + (n + 1) - 1 = μ + n by omega]; ring
  have hrn : Module.finrank ℂ (LinearMap.range Φ) + Module.finrank ℂ K = Module.finrank ℂ A :=
    LinearMap.finrank_range_add_finrank_ker Φ
  show Module.finrank ℂ A ≤ Module.finrank ℂ B + _
  omega

end w_arith.PolynomialLinearAlgebra_1.Core.ContinuousPushforward_1
