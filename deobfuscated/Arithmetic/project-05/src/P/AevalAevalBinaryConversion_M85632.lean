module
public import P.PlaneCoordinateIndependence_M23553
public import P.LogHeightLeSumLogHeight_M61191

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open MvPolynomial w_arith.V.SchemeSetting_1 w_arith.V.EffectiveForm_1 NumberField Height Module Filter IntermediateFieldArithmetic_2

def to_binary_polynomial (H : MvPolynomial (Fin 2) ℤ) : BinaryPolynomial_1 := aeval ![(Polynomial.C Polynomial.X : BinaryPolynomial_1), Polynomial.X] H

theorem aeval_aeval_binary_conversion {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (H : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aevalAeval u v (to_binary_polynomial H) = aeval ![u, v] H := by
  have := comp_aeval_apply (f := ![(Polynomial.C Polynomial.X : BinaryPolynomial_1), Polynomial.X])
    ((Polynomial.aevalAeval u v : BinaryPolynomial_1 →ₐ[ℚ] A).restrictScalars ℤ) H
  rw [AlgHom.restrictScalars_apply] at this
  rw [to_binary_polynomial, this]
  congr 2
  funext i
  fin_cases i <;> simp

theorem intermediate_field_condition_6 : fibonacci_factor_condition := by
  intro G h_loc_12207 K _ _ P s m φ hK hind hreg
  classical
  set a : Fin 4 → K := ![1, P.x, P.y, s] with ha
  have h0 : a 0 = 1 := rfl
  have hb := X_zero_not_mem_cone_ideal a h0
  let V := con_100 a h0
  let L := V.coordinate_field_of_two_families
  let w := derivation_minor_term V (1 : ℚ) hb
  let T : Fin 2 → Fin (V.M + 1) := ![1, 2]
  let t : Fin 2 → L := fun l => w (some (T l))
  let e : L ≃+* K := RingEquiv.ofBijective (theta_polynomial_evaluation a h0) (bijective_of_generating_coordinates a h0 hK)
  have he : ∀ o, e (w o) = o.elim 1 a := eval_cone_coordinate a h0 hb
  have het : ∀ l, e (t l) = ![P.x, P.y] l := fun l => by
    fin_cases l
    exacts [he (some 1), he (some 2)]
  have h_loc_17789 := plane_coords_is_transcendence_basis P
  have htop : IntermediateField.adjoin ℚ (Set.range fun o => e (w o)) = ⊤ := by
    rw [eq_top_iff, ← hK, IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl) <;> apply IntermediateField.subset_adjoin
    exacts [⟨some 1, he _⟩, ⟨some 2, he _⟩, ⟨some 3, he _⟩]
  have h_loc_24996 : (fun l => e (t l)) = ![P.x, P.y] := funext het
  have hq := fun i => eventually_quot_of_size e w htop (e.symm (φ i))
  have hr := fun o => eventually_alg_of_size e t (w o) (by rw [h_loc_24996]; exact h_loc_17789.isAlgebraic.isAlgebraic _)
  obtain ⟨g, h_le_8841, hgr, hgq⟩ :=
    ((eventually_ge_atTop (V.M + m)).and ((eventually_all.2 hr).and (eventually_all.2 hq))).exists
  have hS := finite_bounded_int_mv_polynomials (Fin 2) (G g)
  let finite_place_sum : Finset (MvPolynomial (Fin 2) ℤ) := hS.toFinset.filter (· ≠ 0)
  have int_109 := P.independent.restrictScalars (algebraMap ℤ ℚ).injective_int
  refine ⟨∏ H ∈ finite_place_sum, to_binary_polynomial H, fun h => ?_, fun F _ _ => ?_⟩
  · have := congrArg (Polynomial.aevalAeval P.x P.y) h
    rw [map_zero, map_prod] at this
    obtain ⟨H, hH, hz⟩ := Finset.prod_eq_zero_iff.1 this
    rw [aeval_aeval_binary_conversion] at hz
    exact (Finset.mem_filter.1 hH).2 (int_109.eq_zero_of_aeval_eq_zero H hz)
  have hθ : IntermediateField.adjoin ℚ {(1 : ℚ)} = ⊤ := eq_top_iff.2 fun q _ => by
    simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {(1 : ℚ)}) q
  set H₀ : ℝ := G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  refine (Set.Finite.pi (t := fun _ : Fin 3 => {z : F | logHeight₁ z ≤ H₀}) fun _ => hfin).subset ?_
  rintro p ⟨h_loc_18163, h_loc_12330⟩
  rw [Set.mem_univ_pi]
  intro j
  let x : Fin (V.M + 1) → F := Fin.cons 1 p
  have exists_ad_nilpotent_eigenvector_of_row_pairings : V.DifferentialGenericPoint x := by
    refine ⟨fun h => one_ne_zero (congrFun h 0), fun R hR => ?_⟩
    have hR' : aeval ![P.x, P.y, s] (aeval (Fin.cons 1 X : Fin 4 → MvPolynomial (Fin 3) ℚ) R) = 0 :=
      (aeval_cons_one ![P.x, P.y, s] R).trans (aeval_eq_zero_of_coordinate_relation a R hR)
    exact (aeval_cons_one p R).symm.trans (h_loc_18163 _ hR')
  rcases h_loc_12207 g ℚ 1 V 0 hb 2 m T (fun i => e.symm (φ i)) hθ h_le_8841
      (algebraic_independent_of_equiv_comp e (by rw [← h_loc_24996] at h_loc_17789; exact h_loc_17789.1)) hgr hgq
      (plane_coordinate_independence P e t het m φ hind hreg) F x exists_ad_nilpotent_eigenvector_of_row_pairings one_ne_zero with ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ | hineq
  · exfalso
    have hxy : (fun l => x (T l) / x 0) = ![p 0, p 1] := funext fun l => by fin_cases l <;> exact div_one _
    rw [hxy] at h_loc_9833
    rw [map_prod] at h_loc_12330
    have hmem : H ∈ finite_place_sum := Finset.mem_filter.2 ⟨hS.mem_toFinset.2 h_loc_24104, h_ne_zero_173⟩
    exact Finset.prod_ne_zero_iff.1 h_loc_12330 H hmem (by rw [aeval_aeval_binary_conversion]; exact h_loc_9833)
  · have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀ hd] at hineq
    exact (w_arith.V.PolynomialFieldExtensions.coordinate_height_le_affine_height       p j).trans hineq

end w_arith.Deduction_1.RationalValues_1
