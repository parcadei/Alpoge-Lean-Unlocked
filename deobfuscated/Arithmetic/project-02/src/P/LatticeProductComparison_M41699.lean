import P.ExistsContinuousRootBranch_M16685
import P.OpenSectionFamily_M03102
import P.NatDegreePlanePolynomial_M26656

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.AnalyticDifferentiation
open GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : BoundaryClosedFlags B 1} {u : B → GaloisEquivariantPlaneData k d} {Δ : MvPolynomial (Fin 2) ℂ}
  {O : Set (Space_1 2)} {O₁ : Set (Space_1 1)} {σ : Fin U.finrank_adjoin_le_card_of_galois_labels → Space_1 1 → B} {g : Fin U.finrank_adjoin_le_card_of_galois_labels → Fin k → Space_1 2 → ℂ}

structure AnalyticGroupCoordinatesAtOne (u : B → GaloisEquivariantPlaneData k d) (Δ : MvPolynomial (Fin 2) ℂ) (O : Set (Space_1 2)) (O₁ : Set (Space_1 1))
    (σ : Fin U.finrank_adjoin_le_card_of_galois_labels → Space_1 1 → B) (g : Fin U.finrank_adjoin_le_card_of_galois_labels → Fin k → Space_1 2 → ℂ) : Prop where
  isOpen : IsOpen O
  adapted_coordinate_mem : ∀ ζ ∈ O, exists_valuation_adapted_coordinates ζ ∈ O₁
  eval_ne : ∀ ζ ∈ O, MvPolynomial.eval ζ Δ ≠ 0
  analytic_family_specialization_1 : ∀ i, U.evaluation_chart_condition O₁ (σ i)
  bijOn : ∀ v ∈ O₁, BijOn (fun i => σ i v) univ (U.exists_nearby_value_with_bounded_finset v)
  roots : ∀ i, ∀ ζ ∈ O, BijOn (fun j => g i j ζ) univ {Y | ((u (σ i (exists_valuation_adapted_coordinates ζ))).F (ζ 1)).IsRoot Y}
  differentiableOn : ∀ i j, DifferentiableOn ℂ (g i j) O

def lattice_product_comparison (σ : Fin U.finrank_adjoin_le_card_of_galois_labels → Space_1 1 → B) (g : Fin U.finrank_adjoin_le_card_of_galois_labels → Fin k → Space_1 2 → ℂ) (a : Fin U.finrank_adjoin_le_card_of_galois_labels × Fin k)
    (ζ : Space_1 2) : B × ℂ × ℂ := (σ a.1 (exists_valuation_adapted_coordinates ζ), ζ 1, g a.1 a.2 ζ)

theorem analytic_at_family_eval (l : EquivariantRadialContraction) (hu : ∀ p, U.DifferentiablePointGerm fun x => (u x).1 p) {τ : Space_1 1 → B} (hτ : U.evaluation_chart_condition O₁ τ)
    {ξ : Space_1 2} (hξ : exists_valuation_adapted_coordinates ξ ∈ O₁) (Y : ℂ) :
    AnalyticAt ℂ (fun v : Space_1 2 × ℂ => ((u (τ (exists_valuation_adapted_coordinates v.1))).F (v.1 1)).eval v.2) (ξ, Y) := by
  have h1 : AnalyticAt ℂ (fun v : Space_1 2 × ℂ => v.1 1) (ξ, Y) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt ξ).comp_of_eq analyticAt_fst rfl
  have h2 : ∀ p, AnalyticAt ℂ (fun v : Space_1 2 × ℂ => (u (τ (exists_valuation_adapted_coordinates v.1))).1 p) (ξ, Y) := fun p =>
    (((l.bound_index.analytic_ball_subalgebra 1 O₁ hτ.1).1 _ (hu p O₁ τ hτ)).1 _ hξ).comp_of_eq
      ((analytic_at_adapted_coordinates ξ).comp_of_eq analyticAt_fst rfl) rfl
  simp only [GaloisEquivariantPlaneData.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  exact ((analyticAt_snd.pow _).sub (h1.pow _)).add (Finset.analyticAt_fun_sum _ fun p _ =>
    ((h2 p).mul (h1.pow _)).mul (analyticAt_snd.pow _))

theorem exists_local_branches (l : EquivariantRadialContraction) (hk : 0 < k) (hU : U.radial_contraction_condition) (hu : ∀ p, U.DifferentiablePointGerm fun x => (u x).1 p)
    (hΔ : boundary_plane_regularity U u Δ) {ξ : Space_1 2} (hξ : MvPolynomial.eval ξ Δ ≠ 0) :
    ∃ O O₁, ∃ (σ : Fin U.finrank_adjoin_le_card_of_galois_labels → Space_1 1 → B) (g : Fin U.finrank_adjoin_le_card_of_galois_labels → Fin k → Space_1 2 → ℂ), ξ ∈ O ∧ AnalyticGroupCoordinatesAtOne u Δ O O₁ σ g := by
  obtain ⟨h0, hs⟩ := hΔ ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_local_evaluation_charts l.analytic_family_specialization_1 hU h0
  have hm := mem_ball_self (x := exists_valuation_adapted_coordinates ξ) hr
  choose g hg hroots using fun i => exists_analytic_roots (P := fun ζ => (u (σ i (exists_valuation_adapted_coordinates ζ))).F (ζ 1))
    (analytic_at_family_eval l hu (h1 i) hm) (fun ζ => ArithmeticProducts.plane_polynomial_monic_and_degree hk _ _) (fun ζ => ArithmeticProducts.nat_degree_plane_polynomial_1 hk _ _)
    (hs _ ((h2 _ hm).mapsTo (mem_univ i)))
  obtain ⟨O, hO, hopen, h_mem_1303⟩ := _root_.eventually_nhds_iff.1
    ((continuous_adapted_coordinates.continuousAt.eventually (ball_mem_nhds _ hr)).and
      (((is_open_polynomial_nonvanishing Δ).eventually_mem hξ).and ((eventually_all.2 hroots).and
        (eventually_all.2 fun i => eventually_all.2 fun j => (hg i j).eventually_analyticAt))))
  exact ⟨O, _, σ, g, h_mem_1303, hopen, fun ζ h => (hO ζ h).1, fun ζ h => (hO ζ h).2.1, h1, h2,
    fun i ζ h => (hO ζ h).2.2.1 i, fun i j ζ h => ((hO ζ h).2.2.2 i j).differentiableAt.differentiableWithinAt⟩

omit [TopologicalSpace B] in
theorem plane_projection_fst (z : B × ℂ × ℂ) : exists_valuation_adapted_coordinates ((plane_boundary_flags U u Δ).p z) = U.p z.1 := project_first_pair _ _

theorem boundary_projection_continuous_on (l : EquivariantRadialContraction) (hU : U.radial_contraction_condition) : ContinuousOn (plane_boundary_flags U u Δ).p (plane_boundary_flags U u Δ).Ω := by
  have h : ContinuousOn (fun z : B × ℂ × ℂ => U.p z.1) (plane_boundary_flags U u Δ).Ω :=
    (l.analytic_family_specialization_1 1 B U hU).1.comp continuous_fst.continuousOn fun z hz => hz.1
  exact continuousOn_pi.2 (Fin.forall_fin_two.2
    ⟨continuousOn_pi.1 h 0, (continuous_fst.comp continuous_snd).continuousOn⟩)

namespace AnalyticGroupCoordinatesAtOne

theorem plane_projection_lattice_product (h : AnalyticGroupCoordinatesAtOne u Δ O O₁ σ g) (a : Fin U.finrank_adjoin_le_card_of_galois_labels × Fin k) {ζ : Space_1 2} (hζ : ζ ∈ O) :
    (plane_boundary_flags U u Δ).p (lattice_product_comparison σ g a ζ) = ζ :=
  funext (Fin.forall_fin_two.2 ⟨congrFun ((h.analytic_family_specialization_1 a.1).2.2 _ (h.adapted_coordinate_mem ζ hζ)).2 0, rfl⟩)

theorem evaluation_chart_transfer (h : AnalyticGroupCoordinatesAtOne u Δ O O₁ σ g) (a : Fin U.finrank_adjoin_le_card_of_galois_labels × Fin k) : (plane_boundary_flags U u Δ).evaluation_chart_condition O (lattice_product_comparison σ g a) := by
  refine ⟨h.isOpen, ((h.analytic_family_specialization_1 a.1).2.1.comp continuous_adapted_coordinates.continuousOn h.adapted_coordinate_mem).prodMk
    ((continuous_apply 1).continuousOn.prodMk (h.differentiableOn _ _).continuousOn), fun ζ hζ =>
      ⟨⟨((h.analytic_family_specialization_1 a.1).2.2 _ (h.adapted_coordinate_mem ζ hζ)).1, ?_, (h.roots a.1 ζ hζ).mapsTo (mem_univ a.2)⟩, h.plane_projection_lattice_product a hζ⟩⟩
  exact (congrArg (MvPolynomial.eval · Δ) (h.plane_projection_lattice_product a hζ)).trans_ne (h.eval_ne ζ hζ)

theorem local_section_projection_eq (h : AnalyticGroupCoordinatesAtOne u Δ O O₁ σ g) {z : B × ℂ × ℂ} (hz : z ∈ (plane_boundary_flags U u Δ).Ω)
    (hO : (plane_boundary_flags U u Δ).p z ∈ O) {i : Fin U.finrank_adjoin_le_card_of_galois_labels} (hi : σ i (U.p z.1) = z.1) :
    ∃ j, lattice_product_comparison σ g (i, j) ((plane_boundary_flags U u Δ).p z) = z := by
  obtain ⟨j, -, hj⟩ := (h.roots i _ hO).surjOn (show z.2.2 ∈ _ by
    rw [mem_ofPred_eq, plane_projection_fst, hi]
    exact hz.2.2)
  exact ⟨j, Prod.ext ((congrArg (σ i) (plane_projection_fst z)).trans hi) (Prod.ext rfl hj)⟩

theorem differentiable_boundary_section (h : AnalyticGroupCoordinatesAtOne u Δ O O₁ σ g) {ζ : Space_1 2} (hζ : ζ ∈ O) :
    BijOn (fun a => lattice_product_comparison σ g a ζ) univ ((plane_boundary_flags U u Δ).exists_nearby_value_with_bounded_finset ζ) := by
  refine ⟨fun a _ => (h.evaluation_chart_transfer a).2.2 ζ hζ, ?_, ?_⟩
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - e
    obtain rfl : i = i' := (h.bijOn _ (h.adapted_coordinate_mem ζ hζ)).injOn (mem_univ i) (mem_univ i') (congrArg Prod.fst e)
    rw [(h.roots i ζ hζ).injOn (mem_univ j) (mem_univ j') (congrArg (fun z => z.2.2) e)]
  · rintro z ⟨hz, rfl⟩
    have hb := h.adapted_coordinate_mem _ hζ
    rw [plane_projection_fst] at hb
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hb).surjOn (show z.1 ∈ U.exists_nearby_value_with_bounded_finset (U.p z.1) from ⟨hz.1, rfl⟩)
    obtain ⟨j, hj⟩ := h.local_section_projection_eq hz hζ hi
    exact ⟨(i, j), mem_univ _, hj⟩

theorem local_coordinates_right_inverse (h : AnalyticGroupCoordinatesAtOne u Δ O O₁ σ g) (l : EquivariantRadialContraction) (hU : U.radial_contraction_condition) (a : Fin U.finrank_adjoin_le_card_of_galois_labels × Fin k)
    {ζ : Space_1 2} (hζ : ζ ∈ O) :
    ∀ᶠ z in 𝓝[(plane_boundary_flags U u Δ).Ω] (lattice_product_comparison σ g a ζ), lattice_product_comparison σ g a ((plane_boundary_flags U u Δ).p z) = z := by
  obtain ⟨i, j⟩ := a
  have h1 : Tendsto Prod.fst (𝓝[(plane_boundary_flags U u Δ).Ω] (lattice_product_comparison σ g (i, j) ζ)) (𝓝[U.Ω] (σ i (exists_valuation_adapted_coordinates ζ))) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun z hz => hz.1
  have h2 : Tendsto (plane_boundary_flags U u Δ).p (𝓝[(plane_boundary_flags U u Δ).Ω] (lattice_product_comparison σ g (i, j) ζ)) (𝓝 ζ) := by
    have := boundary_projection_continuous_on l hU _ ((h.evaluation_chart_transfer (i, j)).2.2 ζ hζ).1
    rwa [ContinuousWithinAt, h.plane_projection_lattice_product _ hζ] at this
  have h3 : ∀ᶠ z in 𝓝[(plane_boundary_flags U u Δ).Ω] (lattice_product_comparison σ g (i, j) ζ), ∀ j', j' ≠ j →
      g i j' ((plane_boundary_flags U u Δ).p z) ≠ z.2.2 := by
    refine eventually_all.2 fun j' => eventually_imp_distrib_left.2 fun hj => ?_
    refine ((((h.differentiableOn i j').continuousOn.continuousAt (h.isOpen.mem_nhds hζ)).tendsto.comp h2).prodMk_nhds
      (continuous_snd.comp continuous_snd).continuousWithinAt).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds fun e => hj ?_)
    exact (h.roots i ζ hζ).injOn (mem_univ j') (mem_univ j) e
  filter_upwards [self_mem_nhdsWithin, h1.eventually ((l.analytic_family_specialization_1 1 B U hU).2.2.2.1 O₁ _ (h.analytic_family_specialization_1 i) _ (h.adapted_coordinate_mem ζ hζ)),
    h2.eventually (h.isOpen.mem_nhds hζ), h3] with z hz hi hO eva_108
  obtain ⟨j', hj'⟩ := h.local_section_projection_eq hz hO hi
  obtain rfl : j' = j := by_contra fun hj => eva_108 j' hj (congrArg (fun z => z.2.2) hj')
  exact hj'

end AnalyticGroupCoordinatesAtOne

variable (l : EquivariantRadialContraction) (hk : 0 < k) (hU : U.radial_contraction_condition) (hu : ∀ p, U.DifferentiablePointGerm fun x => (u x).1 p) (hΔ : boundary_plane_regularity U u Δ)
  (h₀ : Δ ≠ 0)
include l hk hU hu hΔ h₀

theorem plane_boundary_radial_contraction : (plane_boundary_flags U u Δ).radial_contraction_condition := by
  refine local_sections_of_nonvanishing_discriminant h₀ (fun z hz => hz.2.1) (boundary_projection_continuous_on l hU) fun ξ hξ => ?_
  obtain ⟨O, O₁, σ, g, h_mem_1303, h⟩ := exists_local_branches l hk hU hu hΔ hξ
  exact ⟨_, inferInstance, O, lattice_product_comparison σ g, h.isOpen, h_mem_1303, h.evaluation_chart_transfer, fun a ζ hζ => h.local_coordinates_right_inverse l hU a hζ,
    fun ζ hζ => h.differentiable_boundary_section hζ⟩

theorem differentiable_germ_of_local_sections {F : B × ℂ × ℂ → ℂ} (hF : ∀ O O₁ (σ : Fin U.finrank_adjoin_le_card_of_galois_labels → Space_1 1 → B) g a, AnalyticGroupCoordinatesAtOne u Δ O O₁ σ g →
    DifferentiableOn ℂ (F ∘ lattice_product_comparison σ g a) O) : (plane_boundary_flags U u Δ).DifferentiablePointGerm F := by
  refine ((l.analytic_family_specialization_1 2 _ _ (plane_boundary_radial_contraction l hk hU hu hΔ h₀)).2.2.2.2.1 F).2 fun z hz => ?_
  obtain ⟨O, O₁, σ, g, hO, h⟩ := exists_local_branches l hk hU hu hΔ hz.2.1
  obtain ⟨a, -, ha⟩ := (h.differentiable_boundary_section hO).surjOn (show z ∈ _ from ⟨hz, rfl⟩)
  exact ⟨O, lattice_product_comparison σ g a, h.evaluation_chart_transfer a, hO, ha, hF O O₁ σ g a h⟩

theorem boundary_coordinate_differentiable_germ : (plane_boundary_flags U u Δ).DifferentiablePointGerm fun z => z.2.2 :=
  differentiable_germ_of_local_sections l hk hU hu hΔ h₀ fun _ _ _ _ a h => h.differentiableOn a.1 a.2

theorem differentiable_germ_pullback {f : B → ℂ} (hf : U.DifferentiablePointGerm f) : (plane_boundary_flags U u Δ).DifferentiablePointGerm fun z => f z.1 :=
  differentiable_germ_of_local_sections l hk hU hu hΔ h₀ fun _ _ _ _ a h => (hf _ _ (h.analytic_family_specialization_1 a.1)).comp
    (fun ζ _ => (analytic_at_adapted_coordinates ζ).differentiableAt.differentiableWithinAt) h.adapted_coordinate_mem

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.AnalyticDifferentiation
