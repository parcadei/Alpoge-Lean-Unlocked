import P.WittColumnTransform_M32587

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

private def point_condition_map_coefficients {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem coeff_map_linear_1 {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (point_condition_map_coefficients L G).coeff b = L (G.coeff b) := rfl

private theorem coeff_eval_linear_map {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (point_condition_map_coefficients L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : point_condition_map_coefficients L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [coeff_map_linear_1, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : point_condition_map_coefficients L (f + g) = point_condition_map_coefficients L f + point_condition_map_coefficients L g := by
      ext b
      simp only [coeff_map_linear_1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem witt_coordinate_base_change {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (Pol_101 R fun _ : ι => m + 1)) + exists_universal_support_polynomial p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (Pol_101 ℤ fun _ : ι => m + 1)) + exists_universal_support_polynomial p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [exists_universal_support_polynomial, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def integral_relation_polynomial {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : RelationTerm fun _ : ι => m + 1) : Pol_101 ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (Pol_101 ℤ fun _ : ι => m + 1)) + exists_universal_support_polynomial p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem aeval_support_polynomial_1 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : Pol_101 R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (Pol_101 R fun _ : ι => m + 1)) + exists_universal_support_polynomial p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (integral_relation_polynomial p m a v)) G := by
  simp only [ev, witt_coordinate_base_change (R := R), WittVector.map_coeff]
  rfl

theorem prime_submodule_condition_holds : coeff_mem_of_weight_threshold := by
  intro h_exists_20 h_loc_9531 p _ m B d K A ι _ _ _ _ _ Z G hB hd hei_109 h_lt_654 γ
  by_contra hγ
  obtain ⟨L, hL, int_109⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have h_mem_505 : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [int_109, Submodule.mem_bot] at this
  let f : Pol_101 K fun _ : ι => m + 1 := point_condition_map_coefficients L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := coeff_map_linear_1 L G
  have key := h_exists_20 h_loc_9531 p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply hei_109
    intro h_le_6652
    exact (mem_support_iff.mp hb) (by rw [hcoeff, h_mem_505 _ h_le_6652])
  · intro a ha c hc
    apply h_lt_654 a ha c
    intro h_loc_5869
    rw [mem_support_iff, aeval_support_polynomial_1, coeff_eval_linear_map, ← aeval_support_polynomial_1] at hc
    exact hc (h_mem_505 _ h_loc_5869)

end w_arith.FixedDegree_1
