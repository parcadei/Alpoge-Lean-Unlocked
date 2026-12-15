import P.ModularScaleParameters_M54040
import P.ValuationLeOneOfIsIntegral_M66038
import P.FormallyEtaleDerivationExtension_M10645
import P.InitialMatrixColumnsMulVec_M00129
import P.LogarithmicFieldHeightNonneg_M95267
import P.DerivationComplementOfBracket_M35502
import P.FinitePlaceMatrixMulLeOne_M39858

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix
open scoped Classical

namespace finite_place_bordered_matrix_factorization

theorem rel_index_prod {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def split_first_coord (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem border_matrix_mul_vec_zero (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (border_matrix d B *ᵥ a) 0 = d * a 0 := by
  simp [border_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem border_matrix_mul_vec_succ (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (border_matrix d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [border_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem finite_place_subgroup_succ (w : FinitePlace F) :
    finite_place_subgroup (n + 1) w = ((finite_place_subgroup 1 w).prod (finite_place_subgroup n w)).comap (split_first_coord F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem local_matrix_lattice_border (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    local_matrix_lattice w (border_matrix d B) =
      ((local_matrix_lattice w !![d]).prod (local_matrix_lattice w B)).comap (split_first_coord F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((border_matrix d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, border_matrix_mul_vec_zero, border_matrix_mul_vec_succ]
  simp [Matrix.mulVec, dotProduct]

end finite_place_bordered_matrix_factorization

theorem finite_place_index_block_diag : finite_place_bordered_matrix_factorization := by
  intro F _ _ n w d B
  unfold finite_place_matrix_bound
  change (finite_place_subgroup (n + 1) w).relIndex (local_matrix_lattice w (border_matrix d B)) =
    (finite_place_subgroup 1 w).relIndex (local_matrix_lattice w !![d]) * (finite_place_subgroup n w).relIndex (local_matrix_lattice w B)
  rw [finite_place_bordered_matrix_factorization.finite_place_subgroup_succ, finite_place_bordered_matrix_factorization.local_matrix_lattice_border,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (finite_place_bordered_matrix_factorization.split_first_coord F n).symm.injective,
    finite_place_bordered_matrix_factorization.rel_index_prod]

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix
open scoped Classical

namespace elimination_polynomial_at_none

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem valuation_matrix_mul_le_one {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem local_matrix_mul {U V : Matrix (Fin n) (Fin n) F} (hU : local_matrix_condition_2 w U)
    (hV : local_matrix_condition_2 w V) : local_matrix_condition_2 w (U * V) :=
  ⟨valuation_matrix_mul_le_one w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem local_matrix_perm (σ : Equiv.Perm (Fin n)) :
    local_matrix_condition_2 w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def matrix_of_coefficients (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def square_matrix_of_coefficients (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem local_condition_of_integral_entries (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    local_matrix_condition_2 w (matrix_of_coefficients c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [matrix_of_coefficients, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [matrix_of_coefficients]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [matrix_of_coefficients, hij'.ne, hj]

theorem local_condition_coefficient_matrix (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    local_matrix_condition_2 w (square_matrix_of_coefficients c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [square_matrix_of_coefficients, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [square_matrix_of_coefficients]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [square_matrix_of_coefficients, hij'.ne', hi]

theorem local_matrix_one : local_matrix_condition_2 w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem valuation_mul_div_le_one {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem schur_border_reduction (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    matrix_of_coefficients (fun i => -(C i 0 / C 0 0)) * C * square_matrix_of_coefficients (fun k => -(C 0 k / C 0 0)) =
      border_matrix (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, matrix_of_coefficients, square_matrix_of_coefficients, border_matrix,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end elimination_polynomial_at_none

open elimination_polynomial_at_none in
theorem exists_local_border_matrix_reduction : elimination_polynomial_at_none := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, local_matrix_one w, local_matrix_one w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [border_matrix, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with h_loc_13171
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [h_loc_13171, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have analytic_geometry : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have h_le_3171 : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, analytic_geometry]; exact hmax (σ i, τ k)
  have h_mem_1497 : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := analytic_geometry ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (h_le_3171 i k) (apply_nonneg w _)
  refine ⟨matrix_of_coefficients (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * square_matrix_of_coefficients (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    local_matrix_mul w (local_condition_of_integral_entries w _ fun i => hquot i 0) (local_matrix_perm w σ),
    local_matrix_mul w (local_matrix_perm w τ) (local_condition_coefficient_matrix w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← schur_border_reduction C hp, h_loc_13171]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (h_mem_1497 _ _) ?_)
    rw [map_neg_eq_map]
    exact valuation_mul_div_le_one w (h_mem_1497 _ _) (h_le_3171 _ _)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix
open scoped Classical

namespace local_matrix_estimate

variable {F ι : Type} [Field F] {n : ℕ}

theorem valuation_dot_product_le_one_1 [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
    (hb : ∀ r, w (b r) ≤ 1) : w (∑ r, c r * b r) ≤ 1 := by
  refine Finset.sum_induction _ (fun x => w x ≤ 1) (fun x y hx hy => ?_) (by simp) ?_
  · exact (FinitePlace.add_le w x y).trans (max_le hx hy)
  · intro r _
    rw [map_mul]
    simpa using mul_le_mul (hc r) (hb r) (by positivity) zero_le_one

theorem mul_vec_row_linear_combination (N : Matrix ι (Fin n) F) (τ : Fin n → ι) (l : ι) (c : Fin n → F)
    (hc : ∀ k, N l k = ∑ r, c r * N (τ r) k) (a : Fin n → F) :
    (N *ᵥ a) l = ∑ r, c r * (N.submatrix τ id *ᵥ a) r := by
  simp only [mulVec, dotProduct, submatrix_apply, id, hc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

end local_matrix_estimate

open local_matrix_estimate in
theorem local_matrix_estimate_holds : local_matrix_estimate := by
  intro hInj h_arg_11273 F ι _ _ _ _ n M Φ w hM dif_105 hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit dif_105))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := h_arg_11273 F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [finite_place_constraint_set, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v wed_100 l
    rw [wed_100]
    obtain ⟨c, hc, nonvanishing_on_closed_ball_of_frequently⟩ := hrows l
    rw [mul_vec_row_linear_combination _ τ l c nonvanishing_on_closed_ball_of_frequently a]
    exact valuation_dot_product_le_one_1 w c _ hc h1

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix

theorem matrix_hypothesis_holds : matrix_specialization_bound := by
  intro h_loc_7730 h_arg_5375 F ι _ _ _ _ n M Φ G w o hG hinj dif_105 hint hbound
  obtain ⟨τ, hτ, -, h_loc_4613⟩ := h_loc_7730 F ι n M Φ w hinj dif_105 hint
  have h_inj_35 := h_arg_5375 F n ((Φ w * M).submatrix τ id) w G (hG.trans h_loc_4613) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := h_inj_35

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix uniform_denominator

namespace lattice_index_finite

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

omit [Fintype ι] in
theorem valuation_mul_vec_le_one (w : FinitePlace F) (A : Matrix ι (Fin n) F) (a : Fin n → F)
    (hA : ∀ l k, w (A l k) ≤ 1) (ha : ∀ k, w (a k) ≤ 1) (l : ι) : w ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine valuation_sum_mul_pow_le_one w _ _ fun k _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA l k) (ha k) (apply_nonneg w _) zero_le_one

theorem finite_place_matrix_entry_le_one_1 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (h : ∀ k, Pi.single k 1 ∈ finite_place_lattice M Φ) (w : FinitePlace F) (l : ι) (k : Fin n) :
    w ((Φ w * M) l k) ≤ 1 := by
  have hk : ∀ (w : FinitePlace F) l, w (((Φ w * M) *ᵥ Pi.single k 1) l) ≤ 1 := h k
  simpa [Matrix.mulVec_single_one] using hk w l

def valuation_operator_weight (x : F) (hx : IsIntegral ℤ x) : 𝓞 F := ⟨x, (mem_integralClosure_iff ℤ F).2 hx⟩

omit [NumberField F] in
@[simp] theorem coe_integral_element (x : F) (hx : IsIntegral ℤ x) : (valuation_operator_weight x hx : F) = x := rfl

theorem subgroup_index_nonzero_of_inclusion (G : AddSubgroup (Fin n → F)) (N : ℕ) (hN : 0 < N)
    (hG : ∀ a ∈ G, ∀ k, IsIntegral ℤ ((N : F) * a k)) :
    ((arithmetic_vector_subgroup F n).addSubgroupOf G).index ≠ 0 := by
  let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne'
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let f : G →+ (Fin n → 𝓞 F ⧸ I) :=
    { toFun := fun a k => Ideal.Quotient.mk I (valuation_operator_weight ((N : F) * a.1 k) (hG a.1 a.2 k))
      map_zero' := by
        funext k
        simp only [AddSubgroup.coe_zero, Pi.zero_apply, mul_zero]
        exact (Ideal.Quotient.mk I).map_zero
      map_add' := fun a b => by
        funext k
        refine (congrArg (Ideal.Quotient.mk I) ?_).trans (map_add _ _ _)
        exact RingOfIntegers.ext (by simp [mul_add]) }
  have exists_det_difference_representation : f.ker ≤ (arithmetic_vector_subgroup F n).addSubgroupOf G := by
    intro a ha
    rw [AddSubgroup.mem_addSubgroupOf]
    intro k
    have hk := congr_fun ((AddMonoidHom.mem_ker).1 ha) k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
    have hc' : ((valuation_operator_weight _ (hG a.1 a.2 k) : 𝓞 F) : F) = (((N : 𝓞 F) * c : 𝓞 F) : F) :=
      congrArg _ hc
    rw [coe_integral_element] at hc'
    push_cast at hc'
    have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_left_cancel₀ hN' hc']
    exact RingOfIntegers.isIntegral_coe c
  have hf : f.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  exact ne_zero_of_dvd_ne_zero hf (AddSubgroup.index_dvd_of_le exists_det_difference_representation)

end lattice_index_finite

open lattice_index_finite in
theorem lattice_index_is_finite : lattice_index_finite := by
  intro F ι _ _ _ _ n M Φ S T G G' hst hunit hG hG'
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have ha' : ∀ k, IsIntegral ℤ (a k) := ha
    rw [← SetLike.mem_coe, hG']
    refine ⟨fun w _ l => valuation_mul_vec_le_one w _ a (finite_place_matrix_entry_le_one_1 hunit w) ?_ l,
      fun w _ k => valuation_le_one_of_is_integral w (ha' k)⟩
    exact fun k => valuation_le_one_of_is_integral w (ha' k)
  · rw [← SetLike.mem_coe, hG'] at ha
    rw [← SetLike.mem_coe, hG]
    intro w l
    by_cases hw : w ∈ T
    · exact ha.1 w hw l
    · exact valuation_mul_vec_le_one w _ a (finite_place_matrix_entry_le_one_1 hunit w) (ha.2 w hw) l
  · obtain ⟨N, hN, hden⟩ := uniform_denominator_exists F ι n M Φ S hst
    refine subgroup_index_nonzero_of_inclusion G N hN fun a ha k => hden a ?_ k
    rw [← hG]
    exact ha

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open scoped Classical

namespace has_integral_basis_1
open uniform_denominator
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem mem_local_matrix_lattice_iff (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ local_matrix_lattice w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem valuation_mul_vec_le_one (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine valuation_sum_mul_pow_le_one w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem number_field_matrix_condition_holds_4 : finite_place_bound_matrix_condition := by
  intro hA h_loc_6968 F _ _ n B w G hG dif_105 hB
  have h_iff_28 : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ finite_place_subgroup n w = arithmetic_vector_subgroup F n := by
    ext a
    simp only [AddSubgroup.mem_inf, h_iff_28]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine integral_of_finite_places_le_one_1 fun v => ?_
      by_cases wed_100 : v = w
      · subst wed_100; exact h2 k
      · exact h1 v wed_100 k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => valuation_le_one_of_is_integral v (ha k)
      exact ⟨⟨valuation_mul_vec_le_one w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ finite_place_subgroup n w = local_matrix_lattice w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((h_iff_28 a).mp ha).1
      · exact valuation_mul_vec_le_one w B hB a ha
    · intro x hx
      choose a harnack_imaginary_part polynomial_differentiation using fun k => hA F w (x k)
      have hxa : x - a ∈ finite_place_subgroup n w := fun k => harnack_imaginary_part k
      have haG : a ∈ G := by
        refine (h_iff_28 a).mpr ⟨fun r => ?_, fun v wed_100 k => polynomial_differentiation k v wed_100⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((mem_local_matrix_lattice_iff w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact valuation_mul_vec_le_one w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := h_loc_6968 F n w B dif_105 hB
  rw [← hcard, finite_place_matrix_bound]
  apply le_of_eq
  change ((finite_place_subgroup n w).relIndex (local_matrix_lattice w B) : ℝ) = ((arithmetic_vector_subgroup F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end has_integral_basis_1

theorem has_integral_basis_holds : has_integral_basis_1 :=
  uniform_place_bound_holds local_absolute_bound_holds
    (linear_independence_reduction_holds archimedean_matrix_estimate exists_invertible_row_minor expand_maximal_minor_by_rows (lattice_embedding_estimate_holds place_bound_of_coordinates)
      (integral_matrix_reduction_holds uniform_denominator_exists place_is_archimedean lattice_index_is_finite
        (absolute_value_condition_of_matrix exists_integral_away_approximation matrix_is_invertible matrix_has_full_rank finite_place_index_block_diag
          exists_local_border_matrix_reduction number_field_matrix_condition_holds_1 has_integral_basis_1.number_field_matrix_condition_holds_4 exists_invertible_row_minor
          expand_maximal_minor_by_rows local_matrix_estimate_holds matrix_hypothesis_holds)
        lattice_index_le_product covolume_le_index_bound) log_discr_estimate_of_field_height)

end w_arith.FixedDegree_1

end
