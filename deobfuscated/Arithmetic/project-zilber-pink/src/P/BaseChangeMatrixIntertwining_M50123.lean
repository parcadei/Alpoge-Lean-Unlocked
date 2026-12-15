module
public import P.MapBasisReductionLe_M72451
public import P.DomainMul_M02695
public import P.KerMaximalAndLiesOver_M07723

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace com_125.Field
open Ari_102

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes}

theorem _root_.com_125.Field.map_scalar_le {R : Type} [CommRing R] {M : int_102 R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : R) (A : M.Sub ι) : A.map (c • (1 : Matrix ι ι R)) ≤ A := by
  rw [int_102.Sub.le_iff_pointwise, int_102.Sub.coe_map_eq_map_arithmetic_action]
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_smul, one_matrix_action]
  exact A.1.smul_mem c hx

theorem base_change_matrix_intertwining (ι : 𝓞 L →+* prime_field_alg_closure P) (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * basis_image_matrix h.ω ι κ = basis_image_matrix h.ω ι κ' * (derivation_frame_base_change h.ω t).map (Int.castRingHom (prime_field_alg_closure P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : prime_field_alg_closure P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, basis_image_matrix, derivation_frame_base_change, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem reduce_scalar_matrix (ι : 𝓞 L →+* prime_field_alg_closure P) (a : 𝓞 L) :
    basis_image_matrix h.ω ι κ * (derivation_frame_base_change h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (prime_field_alg_closure P)) =
      ι a • basis_image_matrix h.ω ι κ := by
  rw [← base_change_matrix_intertwining]
  have : (a • (1 : Matrix κ κ (𝓞 L))).map ι = ι a • (1 : Matrix κ κ (prime_field_alg_closure P)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [this, Matrix.smul_mul, Matrix.one_mul]

theorem reduced_scalar_stable (S : h.W.M.Sub κ) (a : 𝓞 L) :
    (h.A.red P (h.e κ S)).map ((derivation_frame_base_change h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (prime_field_alg_closure P))) ≤
      h.A.red P (h.e κ S) := by
  refine le_trans (h.A.relation_bound_map_int_matrix P (derivation_frame_base_change h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S)).1 ((h.A.red P).mono ?_)
  have e0 : cast_int_matrix ℚ (derivation_frame_base_change h.ω (a • (1 : Matrix κ κ (𝓞 L)))) = derivation_frame_base_change h.b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (derivation_frame_map_cast h.ω h.b h.b_eq _).symm
  rw [e0, ← h.e_map]
  refine OrderHomClass.mono (h.e κ) ?_
  have : toF (𝔽 := L) (a • (1 : Matrix κ κ (𝓞 L))) = (a : L) • (1 : Matrix κ κ L) := by
    ext i j
    by_cases hij : i = j <;> simp [toF, hij]
  rw [this]
  exact map_scalar_le _ _

theorem map_preserves_scalar_stability {X : (h.A.res P).M.Sub (κ × h.D)}
    (hX : ∀ a : 𝓞 L, X.map ((derivation_frame_base_change h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (prime_field_alg_closure P))) ≤ X)
    (t : Matrix κ' κ (𝓞 L)) (a : 𝓞 L) :
    (X.map ((derivation_frame_base_change h.ω t).map (Int.castRingHom (prime_field_alg_closure P)))).map
        ((derivation_frame_base_change h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (prime_field_alg_closure P))) ≤
      X.map ((derivation_frame_base_change h.ω t).map (Int.castRingHom (prime_field_alg_closure P))) := by
  have hc : (derivation_frame_base_change h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (prime_field_alg_closure P)) *
      (derivation_frame_base_change h.ω t).map (Int.castRingHom (prime_field_alg_closure P)) =
      (derivation_frame_base_change h.ω t).map (Int.castRingHom (prime_field_alg_closure P)) *
        (derivation_frame_base_change h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (prime_field_alg_closure P)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← domain_mul, ← domain_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
  rw [int_102.Sub.ring_map_comp_compatible, hc, ← int_102.Sub.ring_map_comp_compatible]
  exact int_102.Sub.map_monomial_1 _ (hX a)

open Classical in
theorem sum_basis_pairing_eq_one (hP : Num_100 L P) (s : Finset (𝓞 L →+* prime_field_alg_closure P)) (hs : ∀ ι, ι ∈ s) :
    ∃ W : Matrix h.D s (prime_field_alg_closure P),
      (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) * W = 1 ∧ W * (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = 1 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hli : LinearIndependent (prime_field_alg_closure P) (fun ι : s => fun j => ι.1 (h.ω j)) :=
    (embedding_eval_coordinates (L := L) (P : ℕ) hP h.ω).comp (fun ι : s => ι.1) Subtype.val_injective
  have hcard : Fintype.card s = Fintype.card h.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
      card_residue_maps_eq_finrank (L := L) (P : ℕ) hP, Module.finrank_eq_card_basis h.b]
  let eqv : h.D ≃ s := Fintype.equivOfCardEq hcard.symm
  let sub_mem_iff_valuation_lt : Matrix s s (prime_field_alg_closure P) := (Matrix.of fun (ι : s) j => ι.1 (h.ω j)).submatrix id eqv.symm
  have hVs : IsUnit sub_mem_iff_valuation_lt := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli.map' (LinearEquiv.funCongrLeft (prime_field_alg_closure P) (prime_field_alg_closure P) eqv.symm).toLinearMap (LinearEquiv.ker _)
  have dif_105 : IsUnit sub_mem_iff_valuation_lt.det := (Matrix.isUnit_iff_isUnit_det sub_mem_iff_valuation_lt).mp hVs
  have hV : (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = sub_mem_iff_valuation_lt.submatrix id eqv := by
    ext ι j
    simp [sub_mem_iff_valuation_lt]
  refine ⟨sub_mem_iff_valuation_lt⁻¹.submatrix eqv id, ?_, ?_⟩
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ eqv.bijective, Matrix.mul_nonsing_inv _ dif_105, Matrix.submatrix_id_id]
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.nonsing_inv_mul _ dif_105,
      Matrix.submatrix_one_equiv]

theorem sum_embedding_components (hP : Num_100 L P) (s : Finset (𝓞 L →+* prime_field_alg_closure P)) (hs : ∀ ι, ι ∈ s)
    (Y : (h.A.res P).M.Sub (κ' × h.D))
    (hY : ∀ a : 𝓞 L, Y.map ((derivation_frame_base_change h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (prime_field_alg_closure P))) ≤ Y) :
    ∑ ι ∈ s, Fin_101.eta_100 (M := (h.A.res P).M) (Y.map (basis_image_matrix h.ω ι κ')) = Fin_101.eta_100 (M := (h.A.res P).M) Y := by
  classical
  obtain ⟨W, hVW, hWV⟩ := h.sum_basis_pairing_eq_one hP s hs
  let h_loc_14134 : Matrix (κ' × s) (κ' × h.D) (prime_field_alg_closure P) :=
    (1 : Matrix κ' κ' (prime_field_alg_closure P)) ⊗ₖ (Matrix.of fun (ι : s) j => ι.1 (h.ω j))
  let analytic_continuity_principle_1 : Matrix (κ' × h.D) (κ' × s) (prime_field_alg_closure P) := (1 : Matrix κ' κ' (prime_field_alg_closure P)) ⊗ₖ W
  have h_loc_8686 : analytic_continuity_principle_1 * h_loc_14134 = 1 := by
    simp only [analytic_continuity_principle_1, h_loc_14134]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hWV, Matrix.one_kronecker_one]
  have height_bihomogeneous_le : ∀ (p : κ' × s) q, h_loc_14134 p q = basis_image_matrix h.ω p.2.1 κ' p.1 q := by
    rintro ⟨k, ι⟩ ⟨k'', j⟩
    by_cases hk : k = k'' <;> simp [h_loc_14134, basis_image_matrix, hk]
  have hlg : Fin_101.eta_100 (M := (h.A.res P).M) (Y.map h_loc_14134) = Fin_101.eta_100 (M := (h.A.res P).M) Y := by
    refine le_antisymm (Fin_101.map_size_le _ _) ?_
    calc Fin_101.eta_100 (M := (h.A.res P).M) Y = Fin_101.eta_100 (M := (h.A.res P).M) ((Y.map h_loc_14134).map analytic_continuity_principle_1) := by
          rw [int_102.Sub.ring_map_comp_compatible, h_loc_8686, int_102.Sub.map_one_1]
      _ ≤ _ := Fin_101.map_size_le _ _
  have h_loc_5384 : ∀ ι' ι : s, ∑ j, W j ι * ι'.1 (h.ω j) = if ι' = ι then 1 else 0 := by
    intro ι' ι
    have := congrFun (congrFun hVW ι') ι
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
  have hpi : Y.map h_loc_14134 = int_102.Sub.wei_100 fun ι : s => Y.map (basis_image_matrix h.ω ι.1 κ') := by
    apply int_102.Sub.ext
    intro y
    rw [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.mem_weighted_product_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ ι
      rw [int_102.Sub.variable_pow_eq_sum_iff_map]
      refine ⟨x, hx, ?_⟩
      funext k
      simp only [binary_map_apply_eq_sum, height_bihomogeneous_le]
    · intro hy
      choose xs hxs hxy using fun ι : s => int_102.Sub.variable_pow_eq_sum_iff_map.mp (hy ι)
      let R : h.D → Matrix (κ' × h.D) (κ' × h.D) (prime_field_alg_closure P) := fun j =>
        (derivation_frame_base_change h.ω (h.ω j • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (prime_field_alg_closure P))
      refine ⟨∑ ι : s, ∑ j, W j ι • arithmeticAction_1 _ (R j) (xs ι), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun ι _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact int_102.Sub.le_iff_pointwise.mp (hY (h.ω j)) (int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨xs ι, hxs ι, rfl⟩)
      · have h_loc_22355 : ∀ j (p : κ' × s) q, (h_loc_14134 * R j) p q = p.2.1 (h.ω j) * basis_image_matrix h.ω p.2.1 κ' p.1 q := by
          intro j p q
          have := congrFun (congrFun (h.reduce_scalar_matrix (κ := κ') p.2.1 (h.ω j)) p.1) q
          rw [Matrix.smul_apply, smul_eq_mul] at this
          rw [← this, Matrix.mul_apply, Matrix.mul_apply]
          simp only [height_bihomogeneous_le, R]
        funext ⟨k, ι'⟩
        have hA : ∀ (ι : s) j, arithmeticAction_1 _ h_loc_14134 (arithmeticAction_1 _ (R j) (xs ι)) (k, ι') =
            ι'.1 (h.ω j) • arithmeticAction_1 _ (basis_image_matrix h.ω ι'.1 κ') (xs ι) k := by
          intro ι j
          rw [matrix_action_comp_1, binary_map_apply_eq_sum, binary_map_apply_eq_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [h_loc_22355, mul_smul]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hA, smul_smul]
        simp only [← Finset.sum_smul, h_loc_5384, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        exact congrFun (hxy ι') k
  rw [← hlg, hpi, Fin_101.product_dimension_eq_sum]
  exact (Finset.sum_coe_sort s fun ι => Fin_101.eta_100 (M := (h.A.res P).M) (Y.map (basis_image_matrix h.ω ι κ'))).symm

theorem sum_embedding_mass (hP : Num_100 L P) (s : Finset (𝓞 L →+* prime_field_alg_closure P)) (hs : ∀ ι, ι ∈ s)
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ ι ∈ s, Fin_101.eta_100 (M := (h.A.res P).M) ((h.integral_basis_reduction ι S).map (t.map ι)) =
      Fin_101.eta_100 (M := (h.A.res P).M) ((h.A.red P (h.e κ S)).map ((derivation_frame_base_change h.ω t).map (Int.castRingHom (prime_field_alg_closure P)))) := by
  have hY := h.map_preserves_scalar_stability (P := P) (h.reduced_scalar_stable (P := P) S) t
  rw [← h.sum_embedding_components hP s hs _ hY]
  refine Finset.sum_congr rfl fun ι _ => ?_
  unfold integral_basis_reduction
  rw [int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, base_change_matrix_intertwining]

theorem frobenius_mass_comparison (ι ι' : 𝓞 L →+* prime_field_alg_closure P) (hι : ∀ x, ι' x = ι x ^ (P : ℕ)) (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    Fin_101.eta_100 (M := (h.A.res P).M) ((h.integral_basis_reduction ι' S).map (t.map ι')) =
      Fin_101.eta_100 (M := (h.A.res P).M) ((h.integral_basis_reduction ι S).map (t.map ι)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : ExpChar (prime_field_alg_closure P) (P : ℕ) := ExpChar.prime P.2
  have hfr : ∀ x : prime_field_alg_closure P, x ^ (P : ℕ) = frobenius (prime_field_alg_closure P) (P : ℕ) x := fun x => by rw [frobenius_def]
  have e1 : t.map ι' = (t.map ι).map (frobenius (prime_field_alg_closure P) (P : ℕ)) := by
    ext i j
    simp [hι, hfr]
  have e2 : basis_image_matrix h.ω ι' κ = (basis_image_matrix h.ω ι κ).map (frobenius (prime_field_alg_closure P) (P : ℕ)) := by
    ext k p
    simp only [basis_image_matrix, Matrix.map_apply]
    split_ifs <;> simp [hι, hfr]
  have key : t.map ι' * basis_image_matrix h.ω ι' κ = (t.map ι * basis_image_matrix h.ω ι κ).map fun x => x ^ (P : ℕ) := by
    rw [e1, e2, ← Matrix.map_mul]
    congr 1
  unfold integral_basis_reduction
  rw [int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, key]
  exact h.frob P _ _

end Ext

end com_125.Field
