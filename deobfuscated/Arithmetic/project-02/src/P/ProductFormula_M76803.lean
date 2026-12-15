module
public import P.LocalValuationCondition_M30898
import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open AlgebraicGeometry CategoryTheory w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace satisfies_product_formula
variable {k : Type} [Field k] {V : ProperIntegralVariety k} (Y : V.X.IdealSheafData)

theorem germ_mem_mapped_ideal_of_mem {U U' : V.X.affineOpens} {x : V.X} (hxU : x ∈ U.1) (h_loc_4638 : x ∈ U'.1)
    {a : Γ(V.X, U'.1)} (ha : a ∈ Y.ideal U') :
    V.X.presheaf.germ U'.1 x h_loc_4638 a ∈ (Y.ideal U).map (V.X.presheaf.germ U.1 x hxU).hom := by
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 U'.2 x ⟨hxU, h_loc_4638⟩
  have hWU : V.X.affineBasicOpen f ≤ U := V.X.basicOpen_le f
  have h_le_7925 : V.X.affineBasicOpen f ≤ U' := by
    show V.X.basicOpen f ≤ U'.1
    rw [hfg]
    exact V.X.basicOpen_le g
  have h₁ := Y.ideal_le_comap_ideal h_le_7925 ha
  rw [Ideal.mem_comap, ← Y.map_ideal hWU] at h₁
  have h₂ := Ideal.mem_map_of_mem (V.X.presheaf.germ (V.X.affineBasicOpen f).1 x hxf).hom h₁
  rw [Ideal.map_map] at h₂
  convert h₂ using 2
  · exact RingHom.ext fun s ↦
      (V.X.presheaf.germ_res_apply (homOfLE (show (V.X.affineBasicOpen f).1 ≤ U.1 from hWU)) x hxf s).symm
  · exact (V.X.presheaf.germ_res_apply (homOfLE (show (V.X.affineBasicOpen f).1 ≤ U'.1 from h_le_7925)) x hxf a).symm


theorem exists_affine_representative_of_mem_germ_ideal {U : V.X.affineOpens} {x : V.X} (hxU : x ∈ U.1)
    {z : V.X.presheaf.stalk x} (hz : z ∈ (Y.ideal U).map (V.X.presheaf.germ U.1 x hxU).hom) :
    ∃ (W : V.X.affineOpens) (hxW : x ∈ W.1), ∃ a ∈ Y.ideal W, V.X.presheaf.germ W.1 x hxW a = z := by
  let _ : Algebra Γ(V.X, U.1) (V.X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨x, hxU⟩
  have := U.2.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff
    (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (V.X.presheaf.stalk x)).mp hz
  have finite_family_of_valuation_bound : IsUnit (V.X.presheaf.germ U.1 x hxU s) :=
    IsLocalization.map_units (V.X.presheaf.stalk x) (⟨s, hs⟩ : (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
  have hxs : x ∈ (V.X.affineBasicOpen s).1 := (V.X.mem_basicOpen s x hxU).mpr finite_family_of_valuation_bound
  have hWU : (V.X.affineBasicOpen s).1 ≤ U.1 := V.X.basicOpen_le s
  have h_ne_zero_245 : IsUnit (V.X.presheaf.map (homOfLE hWU).op s) := V.X.toRingedSpace.isUnit_res_basicOpen s
  obtain ⟨u, hu⟩ : ∃ u : Γ(V.X, (V.X.affineBasicOpen s).1),
      u * V.X.presheaf.map (homOfLE hWU).op s = 1 := h_ne_zero_245.exists_left_inv
  refine ⟨V.X.affineBasicOpen s, hxs, u * V.X.presheaf.map (homOfLE hWU).op a,
    Ideal.mul_mem_left _ _ (Y.ideal_le_comap_ideal (U := V.X.affineBasicOpen s) hWU ha), ?_⟩
  have hres : ∀ b : Γ(V.X, U.1), V.X.presheaf.germ (V.X.affineBasicOpen s).1 x hxs
      (V.X.presheaf.map (homOfLE hWU).op b) = V.X.presheaf.germ U.1 x hxU b := fun b ↦
    V.X.presheaf.germ_res_apply (homOfLE hWU) x hxs b
  have h₁ : V.X.presheaf.germ (V.X.affineBasicOpen s).1 x hxs u * V.X.presheaf.germ U.1 x hxU s = 1 := by
    rw [← hres, ← map_mul]
    exact (congrArg _ hu).trans (map_one _)
  have e' : z * V.X.presheaf.germ U.1 x hxU s = V.X.presheaf.germ U.1 x hxU a := e
  rw [map_mul, hres, ← e', mul_left_comm, h₁, mul_one]

theorem ideal_membership_iff_exists_germ {U : V.X.affineOpens} {x : V.X} (hxU : x ∈ U.1) {f : V.K} :
    f ∈ point_function_set Y x ↔ ∃ z ∈ (Y.ideal U).map (V.X.presheaf.germ U.1 x hxU).hom,
      algebraMap (V.X.presheaf.stalk x) V.K z = f := by
  constructor
  · rintro ⟨U', h_loc_4638, a, ha, rfl⟩
    exact ⟨_, germ_mem_mapped_ideal_of_mem Y hxU h_loc_4638 ha, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨W, hxW, a, ha, rfl⟩ := exists_affine_representative_of_mem_germ_ideal Y hxU hz
    exact ⟨W, hxW, a, ha, rfl⟩

theorem regular_on_affine_of_span_eq {U : V.X.affineOpens} [Nonempty U.1] {n : ℕ} {a : Fin n → Γ(V.X, U.1)}
    (ha : Ideal.span (Set.range a) = Y.ideal U) :
    regular_on_affine_open Y U fun i ↦ V.X.germToFunctionField U.1 (a i) := by
  intro x hxU f
  rw [ideal_membership_iff_exists_germ Y hxU, ← ha, Ideal.map_span, ← Set.range_comp]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
    refine ⟨fun i ↦ algebraMap _ V.K (c i), fun i ↦ ⟨c i, rfl⟩, ?_⟩
    simp [map_sum, Scheme.algebraMap_germ_eq_germToFunctionField (hx := hxU)]
  · rintro ⟨c, hc, rfl⟩
    choose s hs using hc
    refine ⟨∑ i, s i * V.X.presheaf.germ U.1 x hxU (a i),
      Ideal.mem_span_range_iff_exists_fun.mpr ⟨s, rfl⟩, ?_⟩
    simp [map_sum, hs, Scheme.algebraMap_germ_eq_germToFunctionField (hx := hxU)]

theorem affine_ideal_finitely_generated (U : V.X.affineOpens) : (Y.ideal U).FG := by
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.toBase
  have : IsNoetherianRing Γ(V.X, U.1) := IsLocallyNoetherian.component_noetherian U
  exact IsNoetherian.noetherian _

def affine_coordinate {n : ℕ} (g : Fin n → V.K) (i : ℕ) : V.K := if hi : i < n then g ⟨i, hi⟩ else 0

theorem regular_on_affine_extend_indices {U : V.X.affineOpens} {n : ℕ} {g : Fin n → V.K}
    (hg : regular_on_affine_open Y U g) {m : ℕ} (hm : n ≤ m) :
    regular_on_affine_open Y U fun i : Fin m ↦ affine_coordinate g i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  intro x hxU f
  rw [hg x hxU f]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Fin.append c 0, fun i ↦ Fin.addCases (by simpa using hc) (fun _ ↦ ⟨0, by simp⟩) i, ?_⟩
    simp [Fin.sum_univ_add, affine_coordinate]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i ↦ c (Fin.castAdd d i), fun i ↦ hc _, ?_⟩
    simp [Fin.sum_univ_add, affine_coordinate]

end satisfies_product_formula

open satisfies_product_formula in
theorem product_formula_1 : satisfies_product_formula := by
  intro k _ V Y
  refine ⟨fun hY hs ↦ hY (Scheme.IdealSheafData.support_eq_top_iff.mp hs), fun U ↦ ?_⟩
  by_cases hU : Nonempty U.1
  · obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (affine_ideal_finitely_generated Y U)
    refine ⟨n, affine_coordinate fun i ↦ V.X.germToFunctionField U.1 (a i), fun i hi ↦ ?_, fun m hm ↦
      regular_on_affine_extend_indices Y (regular_on_affine_of_span_eq Y ha) hm⟩
    simp [affine_coordinate, Nat.not_lt.mpr hi]
  · exact ⟨0, fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ x hx ↦ (hU ⟨⟨x, hx⟩⟩).elim⟩
end w_arith.MonotoneChainCompleteness.ArithmeticValuations
