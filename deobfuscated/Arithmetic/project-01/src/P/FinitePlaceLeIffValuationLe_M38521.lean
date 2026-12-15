import P.FinitePlaceMatrixBound_M47764

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField IsDedekindDomain HeightOneSpectrum Matrix

namespace is_invertible_matrix

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_le_iff_valuation_le (w : FinitePlace F) (x y : F) :
    w x ≤ w y ↔ w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).le_iff_le

theorem valuation_lt_iff (w : FinitePlace F) (x y : F) :
    w x < w y ↔ w.maximalIdeal.valuation F x < w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).lt_iff_lt

theorem finite_place_le_one_iff_valuation_le_one_1 (w : FinitePlace F) (x : F) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation F x ≤ 1 := by
  simpa using finite_place_le_iff_valuation_le w x 1

theorem one_le_valuation_iff (w : FinitePlace F) (x : F) :
    1 ≤ w x ↔ 1 ≤ w.maximalIdeal.valuation F x := by
  simpa using finite_place_le_iff_valuation_le w 1 x

theorem finite_place_integer_le_one (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 :=
  (finite_place_le_one_iff_valuation_le_one_1 w _).2 (valuation_le_one (K := F) _ x)

theorem valuation_le_iff_mem_ideal_pow (w : FinitePlace F) (x n : 𝓞 F) (hn : n ≠ 0) :
    w (x : F) ≤ w (n : F) ↔ x ∈ w.maximalIdeal.asIdeal ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {n}) := by
  rw [finite_place_le_iff_valuation_le]
  change w.maximalIdeal.valuation F (algebraMap (𝓞 F) F x) ≤
    w.maximalIdeal.valuation F (algebraMap (𝓞 F) F n) ↔ _
  rw [valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_eq_exp_neg_multiplicity _ hn, intValuation_le_pow_iff_mem]

theorem mem_finite_place_subgroup_singleton_iff (w : FinitePlace F) (a : Fin 1 → F) :
    a ∈ finite_place_subgroup 1 w ↔ w (a 0) ≤ 1 := by
  change (∀ k, w (a k) ≤ 1) ↔ _
  simp [Fin.forall_fin_one]

theorem mem_local_matrix_lattice_singleton_iff (w : FinitePlace F) (d : F) (a : Fin 1 → F) :
    a ∈ local_matrix_lattice w !![d] ↔ w (d * a 0) ≤ 1 := by
  change (∀ k, w ((!![d] *ᵥ a) k) ≤ 1) ↔ _
  simp [Matrix.mulVec, dotProduct]

end is_invertible_matrix

open is_invertible_matrix in
theorem matrix_is_invertible : is_invertible_matrix := by
  intro F _ _ w d hd h_loc_18223
  set v := w.maximalIdeal
  have h_loc_15804 : v.valuation F d ≤ 1 := (finite_place_le_one_iff_valuation_le_one_1 w d).1 h_loc_18223
  obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer d h_loc_15804
  have hs1 : w (s : F) = 1 := by
    have h := (valuation_eq_one_iff_notMem (K := F) (v := v)).2 hs
    exact le_antisymm (finite_place_integer_le_one w s) ((one_le_valuation_iff w _).2 h.ge)
  have hwn : w (n : F) = w d := by
    change w (algebraMap (𝓞 F) F n) = w d
    rw [← hns, map_mul]
    change w d * w (s : F) = w d
    rw [hs1, mul_one]
  have form_nonneg_of_mem : n ≠ 0 := by
    rintro rfl
    have : w ((0 : 𝓞 F) : F) = 0 := by simp
    rw [hwn] at this
    exact hd (by simpa using this)
  let g : 𝓞 F →+ local_matrix_lattice w !![d] :=
    { toFun := fun x => ⟨fun _ => (x : F) / d, by
        rw [mem_local_matrix_lattice_singleton_iff, mul_div_cancel₀ _ hd]
        exact finite_place_integer_le_one w x⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_div] }
  let H := (finite_place_subgroup 1 w).addSubgroupOf (local_matrix_lattice w !![d])
  let Φ : 𝓞 F →+ local_matrix_lattice w !![d] ⧸ H := (QuotientAddGroup.mk' H).comp g
  have hsurj : Function.Surjective Φ := by
    intro q
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    obtain ⟨x, hx⟩ := v.exists_valuation_sub_lt_of_integer (x := d * (a : Fin 1 → F) 0)
      ((finite_place_le_one_iff_valuation_le_one_1 w _).1 ((mem_local_matrix_lattice_singleton_iff w d a).1 a.2))
      (Units.mk0 (v.valuation F d) (by simpa using hd))
    refine ⟨x, ?_⟩
    change (QuotientAddGroup.mk (g x) : local_matrix_lattice w !![d] ⧸ H) = QuotientAddGroup.mk a
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, mem_finite_place_subgroup_singleton_iff]
    have hlt : w ((x : F) - d * (a : Fin 1 → F) 0) < w d :=
      (valuation_lt_iff w _ _).2 (by simpa using hx)
    have h_loc_9470 : 0 < w d := FinitePlace.pos_iff.2 hd
    have heq : -((x : F) / d) + (a : Fin 1 → F) 0 = (d * (a : Fin 1 → F) 0 - x) / d := by
      field_simp; ring
    change w (-((x : F) / d) + (a : Fin 1 → F) 0) ≤ 1
    rw [heq, map_div₀, div_le_one h_loc_9470, map_sub_rev]
    exact hlt.le
  have exists_det_difference_representation : Φ.ker = (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← valuation_le_iff_mem_ideal_pow w x n form_nonneg_of_mem, hwn]
    change (QuotientAddGroup.mk (g x) : local_matrix_lattice w !![d] ⧸ H) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, mem_finite_place_subgroup_singleton_iff]
    change w ((x : F) / d) ≤ 1 ↔ _
    rw [map_div₀, div_le_one (FinitePlace.pos_iff.2 hd)]
  have hidx : finite_place_matrix_bound w !![d] =
      Ideal.absNorm (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})) := by
    rw [finite_place_matrix_bound, AddSubgroup.index_eq_card,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv, exists_det_difference_representation,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  rw [hidx, map_pow, Nat.cast_pow, ← hwn]
  exact eq_inv_of_mul_eq_one_right (FinitePlace.apply_mul_absNorm_pow_eq_one w form_nonneg_of_mem)

end w_arith.FixedDegree_1
