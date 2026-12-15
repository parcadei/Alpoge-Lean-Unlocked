module
public import P.ToProperIntegralVariety_M25134
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry CategoryTheory w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace has_arithmetic_model

section Scheme
variable {X : Scheme.{0}} [IsIntegral X] {D : X.IdealSheafData}

omit [IsIntegral X] in
private theorem prime_ideal_of_principal_kernel (hD : ideal_sheaf_condition_2 D) (x : X) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (g : Γ(X, U.1)), D.ideal U = Ideal.span {g} := by
  obtain ⟨-, U, hx, n, f, J, -, blo_104⟩ := hD x
  exact ⟨U, hx, _, blo_104⟩

private theorem generic_point_not_mem_support (hD : ideal_sheaf_condition_2 D) : genericPoint X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, blo_104⟩ := hD (genericPoint X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 :=
      ringKrullDim_eq_zero_of_field X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at blo_104
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, blo_104]; exact Submodule.mem_top)
    (by rwa [X.basicOpen_of_isUnit isUnit_one])

private theorem principal_generator_regular (hD : ideal_sheaf_condition_2 D) {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U.1 x hx g) ≠ 0 := by
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  intro h
  rw [Scheme.algebraMap_germ_eq_germToFunctionField] at h
  have hg0 : g = 0 := Scheme.germToFunctionField_injective X U.1 (by rw [h, map_zero])
  apply generic_point_not_mem_support hD
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (generic_point_mem_open_of_mem hx), Scheme.mem_zeroLocus_iff]
  intro f hf
  rw [SetLike.mem_coe, hg, hg0, Ideal.mem_span_singleton'] at hf
  obtain ⟨c, rfl⟩ := hf
  rw [mul_zero, Scheme.basicOpen_zero]
  exact id

private theorem germ_function_field_eq {U : X.Opens} (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

omit [IsIntegral X] in
private theorem germ_generator_dvd {U W : X.affineOpens} {g : Γ(X, U.1)} {h : Γ(X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    ∃ c : X.presheaf.stalk x, X.presheaf.germ U.1 x hxU g = c * X.presheaf.germ W.1 x hxW h := by
  obtain ⟨f, f', hff', hxf⟩ := exists_basicOpen_le_affine_inter U.2 W.2 x ⟨hxU, hxW⟩
  have h_subset_127 : X.affineBasicOpen f ≤ U := X.affineBasicOpen_le f
  have h_mem_1894 : X.affineBasicOpen f ≤ W := by
    change X.basicOpen f ≤ W.1
    rw [hff']
    exact X.basicOpen_le f'
  have hU' := D.map_ideal h_subset_127
  have hW' := D.map_ideal h_mem_1894
  rw [hg, Ideal.map_span, Set.image_singleton] at hU'
  rw [hh, Ideal.map_span, Set.image_singleton] at hW'
  have hmem := hU'.le.trans hW'.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨X.presheaf.germ (X.affineBasicOpen f).1 x hxf c, ?_⟩
  have := congrArg (X.presheaf.germ (X.affineBasicOpen f).1 x hxf) hc
  simp only [map_mul] at this
  convert this.symm using 2 <;> exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

omit [IsIntegral X] in
private theorem mem_support_iff_germ_nonunit {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) : x ∈ D.support ↔ ¬ IsUnit (X.presheaf.germ U.1 x hx g) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff, hg,
    ← X.mem_basicOpen g x hx]
  constructor
  · exact fun H => H g (Ideal.mem_span_singleton_self g)
  · intro H f hf hxf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [X.basicOpen_mul] at hxf
    exact H hxf.2

end Scheme

private theorem local_generators_associated {k : Type} [Field k] {V : ProperIntegralVariety k} {D : V.X.IdealSheafData}
    (hD : ideal_sheaf_condition_2 D) {U W : V.X.affineOpens} {g : Γ(V.X, U.1)} {h : Γ(V.X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : V.X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    is_unit_at x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU g) /
      algebraMap _ V.K (V.X.presheaf.germ W.1 x hxW h)) := by
  have ha := principal_generator_regular hD hg hxU
  have hb := principal_generator_regular hD hh hxW
  obtain ⟨c, hc⟩ := germ_generator_dvd hg hh hxU hxW
  obtain ⟨d, hd⟩ := germ_generator_dvd hh hg hxW hxU
  refine ⟨div_ne_zero ha hb, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · rw [eq_div_iff hb, ← map_mul, ← hc]
  · rw [inv_div, eq_div_iff ha, ← map_mul, ← hd]

end has_arithmetic_model

open has_arithmetic_model in
theorem arithmetic_model_exists : has_arithmetic_model := by
  intro h_mem_1411 k _ V D hD
  choose U hU g hg using prime_ideal_of_principal_kernel hD
  let D' : V.CartierDivisor :=
    { eqn := fun x => algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))
      locally := fun x => ⟨(U x).1, hU x, fun y hy => by
        rw [germ_function_field_eq (g x) (hU x) hy]
        exact local_generators_associated hD (hg x) (hg y) hy (hU y)⟩ }
  refine ⟨D', fun W h x hx hW => local_generators_associated hD hW (hg x) hx (hU x), ?_, ?_⟩
  · refine h_mem_1411 k V D' V.X (𝟙 V.X) D (fun y => ⟨y, rfl⟩) hD fun y =>
      ⟨V.X.presheaf.germ (U y).1 y (hU y) (g y), U y, hU y, rfl, ?_⟩
    rw [hg y, Ideal.map_span, Set.image_singleton, Scheme.Hom.stalkMap_id]
    rfl
  · ext x
    change ¬ is_unit_at x (algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))) ↔ _
    rw [unit_at_iff_stalk_unit, SetLike.mem_coe, mem_support_iff_germ_nonunit (hg x) (hU x)]

end w_arith.MonotoneChainCompleteness
