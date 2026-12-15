import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace SchemeConstruction

open CategoryTheory AlgebraicGeometry TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma generic_point_mem_of_affine_cover {U : X.Opens} {z : X} (hz : z ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).specializes (Set.mem_univ z)).mem_open U.isOpen hz

lemma algebra_map_germ_eq_generic_germ {U : X.Opens} {z : X} (hz : z ∈ U) (h : genericPoint X ∈ U)
    (a : Γ(X, U)) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.germ_stalkSpecializes_apply hz _ a

lemma stalk_specializes_to_function_field {y z : X} (h : z ⤳ y) (a : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk y) X.functionField a := by
  simp only [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.stalkSpecializes_comp_apply _ _ a

lemma fin_cast_injective (z : X) :
    Function.Injective (algebraMap (X.presheaf.stalk z) X.functionField) :=
  IsFractionRing.injective _ _

lemma is_unit_at_algebra_map_iff {z : X} (a : X.presheaf.stalk z) :
    is_unit_at z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔ IsUnit a := by
  constructor
  · rintro ⟨eva_108, -, b, hb⟩
    refine IsUnit.of_mul_eq_one b (fin_cast_injective z ?_)
    have h0 : algebraMap (X.presheaf.stalk z) X.functionField a ≠ 0 := eva_108
    rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    refine ⟨(map_ne_zero_iff _ (fin_cast_injective z)).2 u.ne_zero, ⟨_, rfl⟩, ⟨(u⁻¹ : _), ?_⟩⟩
    exact map_units_inv (algebraMap (X.presheaf.stalk z) X.functionField) u

lemma valuation_lt_one_iff_mem_maximal_ideal_1 {z : X} (a : X.presheaf.stalk z) :
    regular_at_point z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔
      a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  constructor
  · rintro ⟨b, hb, hba⟩
    rwa [← fin_cast_injective z hba]
  · exact fun ha => ⟨a, ha, rfl⟩

lemma is_open_regular_locus_1 (f : X.functionField) : IsOpen {z | f ∈ localRing_1 z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨a, rfl⟩
  obtain ⟨U, hz, s, rfl⟩ := X.presheaf.exists_germ_eq (x := z) a
  refine ⟨U, fun w hw => ⟨X.presheaf.germ U w hw s, ?_⟩, U.isOpen, hz⟩
  rw [algebra_map_germ_eq_generic_germ hw (generic_point_mem_of_affine_cover hw), algebra_map_germ_eq_generic_germ hz (generic_point_mem_of_affine_cover hz)]

end SchemeConstruction

theorem scheme_stalk_condition : core_local_reduction := by
  intro _ X _
  refine ⟨fun f => ⟨SchemeConstruction.is_open_regular_locus_1 f, ?_, ?_⟩, ?_, ?_⟩
  · exact isOpen_const.and ((SchemeConstruction.is_open_regular_locus_1 f).and (SchemeConstruction.is_open_regular_locus_1 f⁻¹))
  · rintro z ⟨a, rfl⟩
    rw [SchemeConstruction.is_unit_at_algebra_map_iff, SchemeConstruction.valuation_lt_one_iff_mem_maximal_ideal_1, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not]
  · rintro y z h _ ⟨a, rfl⟩
    exact ⟨_, SchemeConstruction.stalk_specializes_to_function_field h a⟩
  · intro U h a z hz
    rw [← SchemeConstruction.algebra_map_germ_eq_generic_germ hz h, SchemeConstruction.is_unit_at_algebra_map_iff,
      AlgebraicGeometry.Scheme.mem_basicOpen X a z hz]
    exact ⟨⟨_, rfl⟩, Iff.rfl⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
