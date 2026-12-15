module
public import P.ConjApply_M41768
public import P.ExistsDescendedAction_M55468

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem exists_finite_linear_decomposition {E L : Type} [Field E] [Field L] [Algebra E L] {g p : ℕ}
    (lam : Fin p → Fin g → E) (x : Fin g → L) (hx : ∀ b, ∑ a, lam b a • x a = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → L) (y : ι → Fin g → E), (∀ j b, ∑ a, lam b a * y j a = 0) ∧
      x = ∑ j, c j • fun a => algebraMap E L (y j a) := by
  classical
  let B := Module.Basis.ofVectorSpace E L
  let s := Finset.univ.biUnion fun a => (B.repr (x a)).support
  refine ⟨s, inferInstance, fun j => B j, fun j a => B.repr (x a) j, fun j b => ?_, ?_⟩
  · have h := congrArg (fun u => B.repr u j) (hx b)
    simpa [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] using h
  · funext a
    have hs : (B.repr (x a)).support ⊆ s :=
      Finset.subset_biUnion_of_mem (fun a => (B.repr (x a)).support) (Finset.mem_univ a)
    conv_lhs => rw [← B.linearCombination_repr (x a), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs (fun i c => c • B i) (fun i _ => zero_smul E (B i))]
    rw [Finset.sum_apply, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.smul_def, mul_comm]

theorem local_valuation_lift_family (h_arg_13460 : number_field_local_valuation_condition) (S : SmoothHomogeneousPresentation) {Ω₁ : Type} [Field Ω₁] [IsAlgClosed Ω₁]
    [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {n p : ℕ} (hn : 0 < n)
    (lam : Fin p → Fin S.ω.g → S.E) (WittCoordinateLift : Fin n → S.G.FieldValuedPoint Ω₁)
    (hframe : ∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, lam b a * v a = 0) ↔
      ∃ D : Derivation S.E Ω₁ Ω₁, S.point_derivation_coordinate D (WittCoordinateLift ⟨0, hn⟩) = fun a => algebraMap S.E Ω₁ (v a))
    {q : ℕ} (e : Fin q → Fin n × Fin p → Ω₁) (h_loc_7525 : Fin q → Fin n × Fin p)
    (h_mem_1664 : ∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.point_derivation_coordinate D (WittCoordinateLift ib.1) a))
    (hlo_136 : ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.point_derivation_coordinate D (WittCoordinateLift ib.1) a), v = ∑ t, v (h_loc_7525 t) • e t)
    (z : Ω₁) (hz : ∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, lam b a • S.point_derivation_coordinate D (WittCoordinateLift ⟨0, hn⟩) a = 0) → D z = 0) :
    IsAlgebraic (gen fun h_arg_11593 : Fin q × (Fin n × Fin p) => e h_arg_11593.1 h_arg_11593.2) z := by
  classical
  set i0 : Fin n := ⟨0, hn⟩
  let W : Derivation S.E Ω₁ Ω₁ →ₗ[Ω₁] (Fin n × Fin p → Ω₁) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.point_derivation_coordinate D (WittCoordinateLift ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [finite_place_condition_3.point_derivation_coordinate_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [finite_place_condition_3.point_derivation_coordinate_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  have hW : ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
      ∑ a, lam ib.2 a • S.point_derivation_coordinate D (WittCoordinateLift ib.1) a), ∃ D, W D = v := by
    intro v wed_100
    change v ∈ Submodule.span Ω₁ (Set.range W) at wed_100
    rw [← LinearMap.coe_range, Submodule.span_eq] at wed_100
    exact wed_100
  obtain ⟨Y, h_le_6454, h_le_5311⟩ := h_arg_13460 S Ω₁ n p WittCoordinateLift lam
  have h_loc_7901 : ∀ y ∈ Y, IsAlgebraic (gen fun h_arg_11593 : Fin q × (Fin n × Fin p) => e h_arg_11593.1 h_arg_11593.2) y := by
    intro y hy
    refine algebraic_of_fixed_by_automorphisms _ y fun s hs => h_le_6454 s (fun D => ?_) y hy
    have hsum := hlo_136 (W D) (Submodule.subset_span ⟨D, rfl⟩)
    obtain ⟨D', hD'⟩ := hW (∑ t, s (W D (h_loc_7525 t)) • e t)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h_mem_1664 t))
    refine ⟨D', ?_⟩
    funext i
    change s (W D i) = W D' i
    rw [hD']
    conv_lhs => rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [hs (t, i)]
  have h_loc_3813 : ∀ (D : Derivation S.E Ω₁ Ω₁) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.point_derivation_coordinate D (WittCoordinateLift i0) a = algebraMap S.E Ω₁ (v b)) → ∀ b, v b = 0 := by
    intro D v wed_100 b
    obtain ⟨u', hu'⟩ := finite_place_condition_3.exists_solution_over_base lam v (S.point_derivation_coordinate D (WittCoordinateLift i0)) wed_100
    have hk : ∀ b, ∑ a, lam b a • (S.point_derivation_coordinate D (WittCoordinateLift i0) a - algebraMap S.E Ω₁ (u' a)) = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E Ω₁ (u' a) = algebraMap S.E Ω₁ (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, wed_100 b, h1, sub_self]
    obtain ⟨ι, _, c, y, hy, hxy⟩ :=
      exists_finite_linear_decomposition lam (fun a => S.point_derivation_coordinate D (WittCoordinateLift i0) a - algebraMap S.E Ω₁ (u' a)) hk
    choose IsRelativeDerivation_1 h_le_2821 using fun j => (hframe (y j)).1 (hy j)
    have hconst : S.point_derivation_coordinate (D - ∑ j, c j • IsRelativeDerivation_1 j) (WittCoordinateLift i0) = fun a => algebraMap S.E Ω₁ (u' a) := by
      change finite_place_condition_3.derivation_coordinates_3 S (WittCoordinateLift i0) (D - ∑ j, c j • IsRelativeDerivation_1 j) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.point_derivation_coordinate D (WittCoordinateLift i0) - ∑ j, c j • S.point_derivation_coordinate (IsRelativeDerivation_1 j) (WittCoordinateLift i0) = _
      simp only [h_le_2821]
      funext a
      have h := congrFun hxy a
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h ⊢
      linear_combination h
    rw [← hu' b]
    exact (hframe u').2 ⟨_, hconst⟩ b
  have hμ : ∀ b, ∀ v : Fin n × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E Ω₁ (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h_loc_3813 D (fun b' => v (i0, b')) (fun b' => congrFun hD (i0, b')) b
  choose N tb yb halg hrep using fun b => h_le_5311 _ (hμ b)
  set valuation_scalar := fun h_arg_11593 : Fin q × (Fin n × Fin p) => e h_arg_11593.1 h_arg_11593.2
  have : CharZero (gen valuation_scalar) := charZero_of_injective_algebraMap (algebraMap ℚ (gen valuation_scalar)).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine IntegralExtensions_2.is_algebraic_of_derivations_zero fun D => ?_
  have hE : ∀ c : S.E, D (algebraMap S.E Ω₁ c) = 0 := fun c =>
    IntegralExtensions_2.derivation_zero_of_algebraic_3 D
      (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap (A := Ω₁)).tower_top (gen valuation_scalar))
  let D' : Derivation S.E Ω₁ Ω₁ :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hE, smul_zero, add_zero,
          smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have h_mem_1528 : ∀ y ∈ (Y : Set Ω₁), D' y = 0 := fun y hy => IntegralExtensions_2.derivation_zero_of_algebraic_3 D (h_loc_7901 y hy)
  have hy0 : ∀ b j, D' (yb b j) = 0 := fun b j =>
    IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D' h_mem_1528 (halg b j).2
  refine hz D' fun b => ?_
  have h := hrep b D'
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  simp [hy0]

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
