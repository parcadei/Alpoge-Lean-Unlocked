module

public import P.ValuationSpecializationCondition_M83944

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open MvPolynomial w_arith.V.EffectiveForm_1

private theorem krull_dim_le_of_integral_injective (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (fun I : PrimeSpectrum S ↦ ⟨I.asIdeal.under R, inferInstance⟩)
    fun _ _ h ↦ Ideal.IsIntegral.under_lt_under (R := R) h

private theorem krull_dim_le_of_trdeg_le (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (n : ℕ) (hn : Algebra.trdeg k A ≤ n) :
    ringKrullDim A ≤ n := by
  obtain ⟨d, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin d) k
  algebraize [g.toRingHom]
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have : Module.Finite P A := hfin
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hinj
  have hd : (d : Cardinal) ≤ n := by
    have h1 : Algebra.trdeg k P = d := by simp [P, MvPolynomial.trdeg_of_isDomain]
    have h2 : Algebra.trdeg P A = 0 := trdeg_eq_zero
    have := trdeg_add_eq k P (A := A)
    rw [h1, h2, add_zero] at this
    exact this.le.trans hn
  have hdn : d ≤ n := by exact_mod_cast hd
  calc ringKrullDim A ≤ ringKrullDim P := krull_dim_le_of_integral_injective P A
    _ = d := by simp [P, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
          ringKrullDim_eq_zero_of_field]
    _ ≤ n := by exact_mod_cast hdn

theorem integral_algebraic_criterion : polynomial_valuation_condition_77 := by
  intro k K _ _ _ n A hA hK
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA
  obtain ⟨s, hs⟩ := hK
  refine krull_dim_le_of_trdeg_le k A n ?_
  calc Algebra.trdeg k A ≤ Algebra.trdeg k K :=
        trdeg_le_of_injective A.val Subtype.val_injective
    _ = n := by simpa using hs.cardinalMk_eq_trdeg.symm

end w_arith.V.SchemeSetting_1
