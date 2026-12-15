import P.BivariateToIterated_M20549

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module w_arith.D

private def iterated_polynomial_to_bivariate {R : Type*} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem iterated_to_bivariate_inverse {R : Type*} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    iterated_polynomial_to_bivariate (bivariate_to_iterated_2 G) = G := by
  have h : iterated_polynomial_to_bivariate.comp (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X]))
      ![C X, X]) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [iterated_polynomial_to_bivariate]
    · intro j
      fin_cases j <;> simp [iterated_polynomial_to_bivariate]
  exact RingHom.congr_fun h G

variable {K : Type} [Field K] [NumberField K]

theorem nat_degree_pos_of_large_height {G : MvPolynomial (Fin 2) K} {i : K →+* Alg_100}
    (hG : HasLargeHeight_1 (MvPolynomial.map i G)) :
    0 < (bivariate_to_iterated_2 G).natDegree := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  by_contra h0
  have hc : bivariate_to_iterated_2 G = C ((bivariate_to_iterated_2 G).coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  set a := (bivariate_to_iterated_2 G).coeff 0
  have h_le_2568 : G = eval₂ MvPolynomial.C (MvPolynomial.X 0) a := by
    rw [← iterated_to_bivariate_inverse G, hc]
    simp [iterated_polynomial_to_bivariate]
  have key : ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) Alg_100 →ₐ[Alg_100] Ω) :
      MvPolynomial (Fin 2) Alg_100 →+* Ω).comp
      ((MvPolynomial.map i).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) =
      ((aeval x : Alg_100[X] →ₐ[Alg_100] Ω) : Alg_100[X] →+* Ω).comp (mapRingHom i) := by
    apply Polynomial.ringHom_ext <;> simp
  have ha : aeval x (a.map i) = 0 := by
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom, RingHom.coe_coe] at this
    rw [← this, ← h_le_2568]
    exact hxy
  have is_unit_of_matrix_base_change : a.map i = 0 := by
    by_contra eva_108
    exact hx ⟨_, eva_108, ha⟩
  have ha0 : a = 0 := (Polynomial.map_eq_zero_iff i.injective).mp is_unit_of_matrix_base_change
  apply hirr.ne_zero
  rw [h_le_2568, ha0]
  simp

theorem specialized_polynomial_ne_zero {G : MvPolynomial (Fin 2) K} {i : K →+* Alg_100}
    (hG : HasLargeHeight_1 (MvPolynomial.map i G))
    (x₀ : K) : (bivariate_to_iterated_2 G).map (evalRingHom x₀) ≠ 0 := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  intro h0
  have hdvd : (C (X - C x₀) : K[X][X]) ∣ bivariate_to_iterated_2 G := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    have := congrArg (fun p => p.coeff j) h0
    simpa [Polynomial.coeff_map] using this
  have h_loc_24136 : (MvPolynomial.X 0 - MvPolynomial.C x₀ : MvPolynomial (Fin 2) K) ∣ G := by
    have := map_dvd iterated_polynomial_to_bivariate hdvd
    rw [iterated_to_bivariate_inverse] at this
    simpa [iterated_polynomial_to_bivariate] using this
  obtain ⟨q, hq⟩ := map_dvd (MvPolynomial.map i) h_loc_24136
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := hu.map (MvPolynomial.eval (fun _ => i x₀))
    simp at this
  · have eva_108 : MvPolynomial.aeval ![x, y] q ≠ 0 := (hu.map (MvPolynomial.aeval ![x, y])).ne_zero
    have h2 := congrArg (MvPolynomial.aeval ![x, y]) hq
    rw [hxy, map_mul] at h2
    have hsub : x - algebraMap Alg_100 Ω (i x₀) = 0 := by
      simpa [eva_108] using h2.symm
    exact hx (by rw [sub_eq_zero.mp hsub]; exact isAlgebraic_algebraMap _)

end ExplicitBounds_1.NumberFieldPlaces_1
