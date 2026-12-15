module
public import P.LieSubalgebraReduction_M77372
public import P.ExistsRangeHom_M05425

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound

open MvPolynomial

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem algebraic_dependence_on_subfamily {E Ω Ω₁ n : Type} [Field E] [Field Ω] [Algebra E Ω] [Field Ω₁]
    [Algebra E Ω₁] (ξ : n → Ω) (h_loc_13854 : n → Ω₁) (T : Finset n)
    (halg : ∀ l, IsAlgebraic (IntermediateField.adjoin E (Set.range fun t : T => ξ t)) (ξ l))
    (hind : AlgebraicIndependent E fun t : T => h_loc_13854 t) (φ : Algebra.adjoin E (Set.range ξ) →ₐ[E] Ω₁)
    (hφ : ∀ l, φ ⟨ξ l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ = h_loc_13854 l) :
    Function.Injective φ := by
  classical
  have hBA : Algebra.adjoin E (Set.range fun t : T => ξ t) ≤ Algebra.adjoin E (Set.range ξ) :=
    Algebra.adjoin_mono (Set.range_subset_iff.mpr fun t => Set.mem_range_self _)
  have hB : (RingHom.ker φ).comap (Subalgebra.inclusion hBA).toRingHom = ⊥ := by
    refine eq_bot_iff.mpr fun b hb => Ideal.mem_bot.mpr ?_
    have hb' : (b : Ω) ∈ (aeval (fun t : T => ξ t) : MvPolynomial T E →ₐ[E] Ω).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact b.2
    obtain ⟨c, hc⟩ := hb'
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hc
    let y : T → Algebra.adjoin E (Set.range ξ) := fun t => ⟨ξ t, Algebra.subset_adjoin (Set.mem_range_self _)⟩
    have hfb : (Subalgebra.inclusion hBA).toRingHom b = aeval y c := by
      apply Subtype.ext
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion, ← hc]
      have wed_100 := comp_aeval_apply (R := E) y (Algebra.adjoin E (Set.range ξ)).val c
      rw [Subalgebra.coe_val] at wed_100
      rw [wed_100]
    have h0 : aeval (fun t : T => h_loc_13854 t) c = 0 := by
      rw [← RingHom.mem_ker.mp (Ideal.mem_comap.mp hb), hfb, comp_aeval_apply]
      exact congrArg (fun z => aeval z c) (funext fun t => (hφ t).symm)
    have hc0 : c = 0 := hind.eq_zero_of_aeval_eq_zero c h0
    exact Subtype.ext (by rw [← hc, hc0, map_zero, ZeroMemClass.coe_zero])
  refine (injective_iff_map_eq_zero φ).mpr fun a ha => ?_
  by_contra ha0
  have hmem : (a : Ω) ∈ IntermediateField.adjoin (IntermediateField.adjoin E (Set.range fun t : T => ξ t))
      (Set.range ξ) := by
    have h1 : (a : Ω) ∈ IntermediateField.adjoin E (Set.range ξ) :=
      IntermediateField.algebra_adjoin_le_adjoin E _ a.2
    exact (IntermediateField.adjoin_le_iff (T := (IntermediateField.adjoin
      (IntermediateField.adjoin E (Set.range fun t : T => ξ t)) (Set.range ξ)).restrictScalars E)).mpr
      (fun x hx => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin (IntermediateField.adjoin E (Set.range fun t : T => ξ t)) (Set.range ξ) hx) h1
  have h_loc_22898 : IsAlgebraic (IntermediateField.adjoin E (Set.range fun t : T => ξ t)) (a : Ω) := by
    have hadj := (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic
      (F := IntermediateField.adjoin E (Set.range fun t : T => ξ t)) (S := Set.range ξ)).mpr
      (by rintro _ ⟨l, rfl⟩; exact halg l)
    exact IntermediateField.isAlgebraic_iff.mp (hadj.isAlgebraic ⟨a, hmem⟩)
  obtain ⟨p, hp0, hpa⟩ := (IsFractionRing.isAlgebraic_iff (Algebra.adjoin E (Set.range fun t : T => ξ t))
    (IntermediateField.adjoin E (Set.range fun t : T => ξ t)) Ω).mpr h_loc_22898
  refine Ideal.comap_ne_bot_of_root_mem (f := (Subalgebra.inclusion hBA).toRingHom) (I := RingHom.ker φ) ha0
    (RingHom.mem_ker.mpr ha) hp0 ?_ hB
  apply Subtype.ext
  have he := Polynomial.hom_eval₂ p (Subalgebra.inclusion hBA).toRingHom
    (Algebra.adjoin E (Set.range ξ)).val.toRingHom a
  have hcomp : (Algebra.adjoin E (Set.range ξ)).val.toRingHom.comp (Subalgebra.inclusion hBA).toRingHom =
      algebraMap (Algebra.adjoin E (Set.range fun t : T => ξ t)) Ω := by
    ext x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val,
      Subalgebra.coe_inclusion, Subalgebra.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hcomp] at he
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val, ← Polynomial.aeval_def] at he
  rw [AlgHom.toRingHom_eq_coe, he, hpa, ZeroMemClass.coe_zero]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraic_coordinate_bound {E Ω Ω₁ n : Type} [Field E] [Field Ω] [Algebra E Ω] [Field Ω₁] [IsAlgClosed Ω₁]
    [Algebra E Ω₁] (ξ : n → Ω) (h_loc_13854 : n → Ω₁) (T : Finset n)
    (halg : ∀ l, IsAlgebraic (IntermediateField.adjoin E (Set.range fun t : T => ξ t)) (ξ l))
    (h : is_specialization_over E ξ h_loc_13854) (hind : AlgebraicIndependent E fun t : T => h_loc_13854 t) (K : IntermediateField E Ω)
    (h_loc_21726 : ∀ l, ξ l ∈ K) (hK : ∀ y : K, IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) (y : Ω)) :
    ∃ f : K →ₐ[E] Ω₁, ∀ l, f ⟨ξ l, h_loc_21726 l⟩ = h_loc_13854 l := by
  have hA : Algebra.adjoin E (Set.range ξ) = (aeval ξ : MvPolynomial n E →ₐ[E] Ω).range :=
    Algebra.adjoin_range_eq_range_aeval E ξ
  obtain ⟨φ₀, hφ₀⟩ := intermediate_field_condition_108.exists_range_hom (E := E) ξ h_loc_13854 h
  obtain ⟨φ, hφ⟩ : ∃ φ : Algebra.adjoin E (Set.range ξ) →ₐ[E] Ω₁,
      ∀ l, φ ⟨ξ l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ = h_loc_13854 l := by
    refine ⟨φ₀.comp (Subalgebra.equivOfEq _ _ hA).toAlgHom, fun l => ?_⟩
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.equivOfEq_apply]
    exact hφ₀ l
  have hinj := algebraic_dependence_on_subfamily ξ h_loc_13854 T halg hind φ hφ
  obtain ⟨g, hg⟩ : ∃ g : IntermediateField.adjoin E (Set.range ξ) →ₐ[E] Ω₁,
      ∀ l, g ⟨ξ l, IntermediateField.subset_adjoin E _ (Set.mem_range_self l)⟩ = h_loc_13854 l := by
    refine ⟨IsFractionRing.liftAlgHom (K := IntermediateField.adjoin E (Set.range ξ)) hinj, fun l => ?_⟩
    have e : (⟨ξ l, IntermediateField.subset_adjoin E _ (Set.mem_range_self l)⟩ :
        IntermediateField.adjoin E (Set.range ξ)) = algebraMap (Algebra.adjoin E (Set.range ξ))
          (IntermediateField.adjoin E (Set.range ξ)) ⟨ξ l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ :=
      Subtype.ext (IntermediateField.algebraAdjoinAdjoin.coe_algebraMap E (Set.range ξ)
        ⟨ξ l, Algebra.subset_adjoin (Set.mem_range_self l)⟩).symm
    rw [e, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact hφ l
  obtain ⟨F, hF⟩ := IntermediateField.exists_algHom_adjoin_of_splits' (F := E) (E := Ω) (K := Ω₁)
    (S := (K : Set Ω)) g fun s hs => ⟨(hK ⟨s, hs⟩).isIntegral, IsAlgClosed.splits _⟩
  have h_le_1590 : K ≤ (IntermediateField.adjoin (IntermediateField.adjoin E (Set.range ξ)) (K : Set Ω)).restrictScalars E :=
    fun y hy => by
      rw [IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin (IntermediateField.adjoin E (Set.range ξ)) (K : Set Ω) hy
  refine ⟨F.comp (IntermediateField.inclusion h_le_1590), fun l => ?_⟩
  have h_finite_128 := DFunLike.congr_fun hF ⟨ξ l, IntermediateField.subset_adjoin E _ (Set.mem_range_self l)⟩
  simp only [AlgHom.domRestrict, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at h_finite_128
  change F (IntermediateField.inclusion h_le_1590 ⟨ξ l, h_loc_21726 l⟩) = h_loc_13854 l
  rw [← hg l, ← h_finite_128]
  refine congrArg F (Subtype.ext ?_)
  rw [IntermediateField.coe_inclusion, IntermediateField.coe_algebraMap_apply, IntermediateField.algebraMap_apply]

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
