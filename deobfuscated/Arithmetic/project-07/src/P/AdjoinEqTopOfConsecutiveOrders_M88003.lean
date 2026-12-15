module
public import P.DedekindDomainExtensionCondition_M78959

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial IntermediateField

namespace matrix_polynomial_bound

abbrev map_to_fraction_polynomial (G : ℚ[X][X]) : (FractionRing ℚ[X])[X] := G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))

abbrev generic_root (G : ℚ[X][X]) : AdjoinRoot (map_to_fraction_polynomial G) := algebraMap ℚ[X] _ X

theorem irreducible_map_fraction_polynomial {G : ℚ[X][X]} (hG : Irreducible G) (hpos : 0 < G.natDegree) :
    Irreducible (map_to_fraction_polynomial G) :=
  (hG.isPrimitive hpos.ne').irreducible_iff_irreducible_map_fraction_map.mp hG

theorem aeval_generic_coordinate (G : ℚ[X][X]) (p : ℚ[X]) : aeval (generic_root G) p = algebraMap ℚ[X] _ p := by
  rw [generic_root, aeval_algebraMap_apply, aeval_X_left_apply]


theorem generic_coordinate_transcendental (G : ℚ[X][X]) [Fact (Irreducible (map_to_fraction_polynomial G))] : Transcendental ℚ (generic_root G) := by
  have hinj : Function.Injective (algebraMap ℚ[X] (AdjoinRoot (map_to_fraction_polynomial G))) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_polynomial G))]
    exact (algebraMap (FractionRing ℚ[X]) _).injective.comp (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [generic_root, transcendental_algebraMap_iff hinj]
  exact transcendental_X ℚ

theorem aeval_generic_root (G : ℚ[X][X]) :
    G.eval₂ (aeval (generic_root G) : ℚ[X] →ₐ[ℚ] _).toRingHom (AdjoinRoot.root (map_to_fraction_polynomial G)) = 0 := by
  have h : (aeval (generic_root G) : ℚ[X] →ₐ[ℚ] _).toRingHom =
      (AdjoinRoot.of (map_to_fraction_polynomial G)).comp (algebraMap ℚ[X] (FractionRing ℚ[X])) := by
    ext p
    · exact DFunLike.congr_fun (RingHom.ext_rat _ _) p
    · simp [generic_root, IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_polynomial G))]
  rw [h, ← eval₂_map, AdjoinRoot.eval₂_root]

theorem mem_adjoin_iff_fraction_image (G : ℚ[X][X]) [Fact (Irreducible (map_to_fraction_polynomial G))] (z : AdjoinRoot (map_to_fraction_polynomial G)) :
    z ∈ ℚ⟮generic_root G⟯ ↔ ∃ f, algebraMap (FractionRing ℚ[X]) _ f = z := by
  constructor
  · intro hz
    have hle : ℚ⟮generic_root G⟯ ≤ (IsScalarTower.toAlgHom ℚ (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_polynomial G))).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨algebraMap ℚ[X] _ X,
        (IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_polynomial G)) X).symm⟩
    exact hle hz
  · rintro ⟨f, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective ℚ[X] f
    have hmem (p : ℚ[X]) : algebraMap (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_polynomial G))
        (algebraMap ℚ[X] _ p) ∈ ℚ⟮generic_root G⟯ := by
      rw [← IsScalarTower.algebraMap_apply, ← aeval_generic_coordinate]
      exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ (generic_root G))
    rw [map_div₀]
    exact div_mem (hmem a) (hmem b)

theorem nat_degree_eq_adjoin_root_finrank (G : ℚ[X][X]) [Fact (Irreducible (map_to_fraction_polynomial G))] :
    G.natDegree = Module.finrank ℚ⟮generic_root G⟯ (AdjoinRoot (map_to_fraction_polynomial G)) := by
  let i : FractionRing ℚ[X] ≃+* ℚ⟮generic_root G⟯ := RingEquiv.ofBijective
    ((algebraMap (FractionRing ℚ[X]) _).codRestrict ℚ⟮generic_root G⟯
      fun f => (mem_adjoin_iff_fraction_image G _).mpr ⟨f, rfl⟩)
    ⟨fun f g h => (algebraMap (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_polynomial G))).injective
      (congrArg Subtype.val h),
     fun z => by
      obtain ⟨f, hf⟩ := (mem_adjoin_iff_fraction_image G z).mp z.2
      exact ⟨f, Subtype.ext hf⟩⟩
  have eva_108 : map_to_fraction_polynomial G ≠ 0 := (Fact.out : Irreducible (map_to_fraction_polynomial G)).ne_zero
  rw [← Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) (RingHom.ext fun _ => rfl),
    (AdjoinRoot.powerBasis eva_108).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))]

theorem adjoin_eq_top_of_consecutive_orders (G : ℚ[X][X]) [Fact (Irreducible (map_to_fraction_polynomial G))] :
    ℚ⟮generic_root G, AdjoinRoot.root (map_to_fraction_polynomial G)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun z _ => AdjoinRoot.induction_on _ z fun p => ?_
  have hcoeff (f : FractionRing ℚ[X]) : algebraMap (FractionRing ℚ[X]) _ f ∈
      ℚ⟮generic_root G, AdjoinRoot.root (map_to_fraction_polynomial G)⟯ :=
    adjoin.mono ℚ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      ((mem_adjoin_iff_fraction_image G _).mpr ⟨f, rfl⟩)
  have scaled_root_bound : AdjoinRoot.root (map_to_fraction_polynomial G) ∈ ℚ⟮generic_root G, AdjoinRoot.root (map_to_fraction_polynomial G)⟯ :=
    subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hcoeff _) (pow_mem scaled_root_bound _)

end matrix_polynomial_bound

open matrix_polynomial_bound in
theorem matrix_polynomial_estimate : matrix_polynomial_bound := by
  intro G hG hpos
  have : Fact (Irreducible (map_to_fraction_polynomial G)) := ⟨irreducible_map_fraction_polynomial hG hpos⟩
  exact ⟨AdjoinRoot (map_to_fraction_polynomial G), inferInstance, inferInstance, generic_root G, AdjoinRoot.root (map_to_fraction_polynomial G),
    { transcendental := generic_coordinate_transcendental G
      adjoin_eq := adjoin_eq_top_of_consecutive_orders G
      root := aeval_generic_root G
      natDegree_pos := hpos
      natDegree_eq := nat_degree_eq_adjoin_root_finrank G }⟩

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
