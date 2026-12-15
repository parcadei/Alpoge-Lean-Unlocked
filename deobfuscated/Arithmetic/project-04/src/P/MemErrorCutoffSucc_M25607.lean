module
public import P.NormalizedAevalMemChart_M58367

@[expose] public section

noncomputable section

namespace w_arith.number_field_valuation_condition_1

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem sq_mul_derivation_div (D : Derivation B K K) (u : K) {v : K} (wed_100 : v ≠ 0) :
    v ^ 2 * D (u / v) = v * D u - u * D v := by
  have h : D u = D (u / v * v) := by rw [div_mul_cancel₀ u wed_100]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem derivation_mem_chart {y : ι → K} (D : Derivation B K K) {c : ι}
    (hD : ∀ a, D (y a / y c) ∈ exists_chart_for_parameter_fiber B y c) {f : K} (hf : f ∈ exists_chart_for_parameter_fiber B y c) : D f ∈ exists_chart_for_parameter_fiber B y c := by
  unfold exists_chart_for_parameter_fiber at *
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hD a
  | algebraMap r => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hz) (mul_mem hz' hx)

namespace GeneratingPointData

variable {y : ι → K} (P : GeneratingPointData B ν g y)

theorem sum_mul_eq_volume_det_update_row (E : Fin g → ν) (i : Fin g) (v : Fin g → K) :
    ∑ j, P.polynomial_list_entry E i j * v j =
      P.volume * ((Matrix.of fun i j => P.index_eq (E i) j).updateRow i v).det := by
  have h : v = ∑ j, v j • (Pi.single j 1 : Fin g → K) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, ← Matrix.cramer_transpose_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
    polynomial_list_entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem derivative_eq_det_update_row (E : Fin g → ν) (i : Fin g) (f : K) : P.field E i f =
    P.volume * ((Matrix.of fun i j => P.index_eq (E i) j).updateRow i fun j => P.deriv j f).det := by
  rw [← P.sum_mul_eq_volume_det_update_row]
  simp [field]

theorem minor_update_expansion (E : Fin g → ν) (i : Fin g) (e : ν) :
    ∑ j, P.polynomial_list_entry E i j * P.index_eq e j = algebraMap B K (P.minor (Function.update E i e)) := by
  rw [P.sum_mul_eq_volume_det_update_row, P.matrix_strict_bound]
  congr 2
  ext k l
  by_cases h : k = i
  · subst h; simp
  · simp [Matrix.updateRow_apply, Function.update_apply, h]

theorem matrix_relation_of_mem_span (E : Fin g → ν) (v : Fin g → K) :
    algebraMap B K (P.minor E) • v = ∑ i, (∑ j, P.polynomial_list_entry E i j * v j) • P.index_eq (E i) := by
  simp_rw [P.sum_mul_eq_volume_det_update_row, P.matrix_strict_bound]
  set A := Matrix.of fun i j => P.index_eq (E i) j with hA
  have h := Matrix.mulVec_cramer A.transpose v
  rw [Matrix.det_transpose] at h
  ext k
  have hk := congrFun h k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply,
    Pi.smul_apply, smul_eq_mul] at hk
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_assoc, ← hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hA, Matrix.of_apply]
  ring

theorem derivation_cross_difference_mem (E : Fin g → ν) (i : Fin g) (a b : ι) :
    y b * P.field E i (y a) - y a * P.field E i (y b) ∈ local_sq_error_cutoff_estimate B y 2 := by
  let L : (Fin g → K) →ₗ[B] K :=
    { toFun := fun v => ∑ j, P.polynomial_list_entry E i j * v j
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum] }
  have hL : y b * P.field E i (y a) - y a * P.field E i (y b) =
      L (fun j => y b * P.deriv j (y a) - y a * P.deriv j (y b)) := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    simp [field, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hL]
  have hle : Submodule.span B {v | ∃ w ∈ local_sq_error_cutoff_estimate B y 2, ∃ e, v = w • P.index_eq e} ≤
      (local_sq_error_cutoff_estimate B y 2).comap L := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, e, rfl⟩
    have h : L (w • P.index_eq e) = P.minor (Function.update E i e) • w := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Algebra.smul_def (P.minor _) w, ← P.minor_update_expansion, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [SetLike.mem_coe, Submodule.mem_comap, h]
    exact Submodule.smul_mem _ _ hw
  exact hle (P.wronskian a b)

theorem field_mem_chart (hy : ∀ a, y a ≠ 0) (E : Fin g → ν) (i : Fin g) {c : ι} {f : K} (hf : f ∈ exists_chart_for_parameter_fiber B y c) :
    P.field E i f ∈ exists_chart_for_parameter_fiber B y c := by
  refine derivation_mem_chart _ (fun a => ?_) hf
  have h := sq_mul_derivation_div (P.field E i) (y a) (hy c)
  have e : P.field E i (y a / y c) =
      (y c * P.field E i (y a) - y a * P.field E i (y c)) / y c ^ 2 := by
    rw [← h, mul_div_cancel_left₀ _ (pow_ne_zero 2 (hy c))]
  rw [e]
  exact normalized_aeval_mem_chart_1 (P.derivation_cross_difference_mem E i a c) c

theorem mem_error_cutoff_succ (hy : ∀ a, y a ≠ 0) (E : Fin g → ν) (i : Fin g) (c : ι) {m : ℕ} {s : K}
    (hs : s ∈ local_sq_error_cutoff_estimate B y m) : y c ^ (m + 2) * P.field E i (s / y c ^ m) ∈ local_sq_error_cutoff_estimate B y (m + 2) := by
  let φ : ℕ → K →ₗ[B] K := fun n =>
    { toFun := fun s => y c ^ (n + 2) * P.field E i (s / y c ^ n)
      map_add' := fun s t => by simp [add_div, mul_add]
      map_smul' := fun r s => by simp [smul_div_assoc] }
  suffices h : ∀ n, local_sq_error_cutoff_estimate B y n ≤ (local_sq_error_cutoff_estimate B y (n + 2)).comap (φ n) by exact h m hs
  intro n
  induction n with
  | zero =>
    show Submodule.span B (Set.range y) ^ 0 ≤ _
    rw [pow_zero, Submodule.one_le]
    simp [φ]
  | succ k ih =>
    show Submodule.span B (Set.range y) ^ (k + 1) ≤ _
    rw [pow_succ', Submodule.mul_le]
    intro u hu t ht
    have hk : y c ^ (k + 2) * P.field E i (t / y c ^ k) ∈ local_sq_error_cutoff_estimate B y (k + 2) := ih ht
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have hc := hy c
      have e : y a * t / y c ^ (k + 1) = y a / y c * (t / y c ^ k) := by
        field_simp
        ring
      simp only [Submodule.mem_comap, φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have key : y c ^ (k + 1 + 2) * (y a / y c * P.field E i (t / y c ^ k) +
          t / y c ^ k * P.field E i (y a / y c)) =
          y a * (y c ^ (k + 2) * P.field E i (t / y c ^ k)) +
          t * y c * (y c ^ 2 * P.field E i (y a / y c)) := by
        field_simp
        ring
      rw [key, sq_mul_derivation_div _ _ hc]
      refine add_mem ?_ ?_
      · have h1 := local_cutoff_mul_mem (by simpa using coordinate_pow_mem (B := B) y a 1) hk
        rwa [show 1 + (k + 2) = k + 1 + 2 by omega] at h1
      · have h1 := local_cutoff_mul_mem (local_cutoff_mul_mem ht (by simpa using coordinate_pow_mem (B := B) y c 1))
          (P.derivation_cross_difference_mem E i a c)
        exact h1
    | zero => simp
    | add x z _ _ hx hz =>
      rw [add_mul]
      exact add_mem hx hz
    | smul r x _ hx =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r hx

theorem coordinate_deriv_div {c : ι} (hc : y c ≠ 0) (a : ι) : (fun j => P.deriv j (y a / y c)) =
    (y c ^ 2)⁻¹ • fun j => y c * P.deriv j (y a) - y a * P.deriv j (y c) := by
  ext j
  rw [Pi.smul_apply, smul_eq_mul, ← sq_mul_derivation_div (P.deriv j) (y a) hc,
    inv_mul_cancel_left₀ (pow_ne_zero 2 hc)]

theorem derivation_mem_span_of_vanish (hy : ∀ a, y a ≠ 0) {c : ι} {f : K} (hf : f ∈ exists_chart_for_parameter_fiber B y c) :
    (fun j => P.deriv j f) ∈ Submodule.span (exists_chart_for_parameter_fiber B y c) (Set.range P.index_eq) := by
  set S := Submodule.span (exists_chart_for_parameter_fiber B y c) (Set.range P.index_eq)
  rw [exists_chart_for_parameter_fiber] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [P.coordinate_deriv_div (hy c) a]
    suffices h : ∀ W ∈ Submodule.span B {v | ∃ w ∈ local_sq_error_cutoff_estimate B y 2, ∃ e, v = w • P.index_eq e},
        (y c ^ 2)⁻¹ • W ∈ S from h _ (P.wronskian a c)
    intro W hW
    induction hW using Submodule.span_induction with
    | mem v wed_100 =>
      obtain ⟨w, hw, e, rfl⟩ := wed_100
      rw [smul_smul]
      have h : (y c ^ 2)⁻¹ * w ∈ exists_chart_for_parameter_fiber B y c := by
        rw [inv_mul_eq_div]
        exact normalized_aeval_mem_chart_1 hw c
      exact S.smul_mem (⟨_, h⟩ : exists_chart_for_parameter_fiber B y c) (Submodule.subset_span ⟨e, rfl⟩)
    | zero => simp
    | add v w _ _ wed_100 hw =>
      rw [smul_add]
      exact S.add_mem wed_100 hw
    | smul r v _ wed_100 =>
      rw [smul_comm]
      exact S.smul_of_tower_mem r wed_100
  | algebraMap r =>
    rw [show (fun j => P.deriv j (algebraMap B K r)) = 0 from funext fun j => by simp]
    exact S.zero_mem
  | add x z _ _ hx hz =>
    rw [show (fun j => P.deriv j (x + z)) = (fun j => P.deriv j x) + fun j => P.deriv j z from
      funext fun j => map_add _ _ _]
    exact S.add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [show (fun j => P.deriv j (x * z)) = x • (fun j => P.deriv j z) + z • fun j => P.deriv j x from
      funext fun j => Derivation.leibniz _ _ _]
    exact S.add_mem (S.smul_mem (⟨x, hx'⟩ : exists_chart_for_parameter_fiber B y c) hz) (S.smul_mem (⟨z, hz'⟩ : exists_chart_for_parameter_fiber B y c) hx)

theorem index_mem_span_ratio_derivatives (hy : ∀ a, y a ≠ 0) (c : ι) (e : ν) :
    P.index_eq e ∈ Submodule.span (exists_chart_for_parameter_fiber B y c) (Set.range fun a j => P.deriv j (y a / y c)) := by
  set T := Submodule.span (exists_chart_for_parameter_fiber B y c) (Set.range fun a j => P.deriv j (y a / y c))
  have hc := hy c
  rw [← inv_smul_smul₀ (pow_ne_zero 4 hc) (P.index_eq e)]
  suffices h : ∀ W ∈ Submodule.span B {v | ∃ w ∈ local_sq_error_cutoff_estimate B y 2, ∃ a b,
      v = w • fun j => y b * P.deriv j (y a) - y a * P.deriv j (y b)}, (y c ^ 4)⁻¹ • W ∈ T from
    h _ (P.gradient c e)
  intro W hW
  induction hW using Submodule.span_induction with
  | mem v wed_100 =>
    obtain ⟨w, hw, a, b, rfl⟩ := wed_100
    have h : (y c ^ 4)⁻¹ • w • (fun j => y b * P.deriv j (y a) - y a * P.deriv j (y b)) =
        (w / y c ^ 2) • ((y b / y c) • (fun j => P.deriv j (y a / y c)) -
          (y a / y c) • fun j => P.deriv j (y b / y c)) := by
      rw [P.coordinate_deriv_div hc a, P.coordinate_deriv_div hc b]
      ext j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [h]
    refine T.smul_mem (⟨_, normalized_aeval_mem_chart_1 hw c⟩ : exists_chart_for_parameter_fiber B y c) (T.sub_mem ?_ ?_)
    · exact T.smul_mem (⟨_, div_coordinate_mem_chart_1 y b c⟩ : exists_chart_for_parameter_fiber B y c) (Submodule.subset_span ⟨a, rfl⟩)
    · exact T.smul_mem (⟨_, div_coordinate_mem_chart_1 y a c⟩ : exists_chart_for_parameter_fiber B y c) (Submodule.subset_span ⟨b, rfl⟩)
  | zero => simp
  | add v w _ _ wed_100 hw =>
    rw [smul_add]
    exact T.add_mem wed_100 hw
  | smul r v _ wed_100 =>
    rw [smul_comm]
    exact T.smul_of_tower_mem r wed_100

theorem det_mem_of_rows_mem_span {α : Type} (A : Subalgebra B K) (N : Submodule A K)
    (V : α → Fin g → K) (hV : ∀ F : Fin g → α, P.volume * (Matrix.of fun i j => V (F i) j).det ∈ N)
    (M : Matrix (Fin g) (Fin g) K) (hM : ∀ i, M i ∈ Submodule.span A (Set.range V)) :
    P.volume * M.det ∈ N := by
  suffices h : ∀ (s : Finset (Fin g)) (M : Matrix (Fin g) (Fin g) K),
      (∀ i ∈ s, M i ∈ Submodule.span A (Set.range V)) → (∀ i ∉ s, ∃ x, M i = V x) →
        P.volume * M.det ∈ N by
    exact h Finset.univ M (fun i _ => hM i) (fun i hi => absurd (Finset.mem_univ i) hi)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro M _ hM
    choose F hF using fun i => hM i (by simp)
    convert hV F using 3
    ext i j
    simp [hF]
  | insert a s ha ih =>
    intro M hs hM'
    have key : ∀ v ∈ Submodule.span A (Set.range V), P.volume * (M.updateRow a v).det ∈ N := by
      intro v wed_100
      induction wed_100 using Submodule.span_induction with
      | mem v wed_100 =>
        obtain ⟨x, rfl⟩ := wed_100
        refine ih _ (fun i hi => ?_) (fun i hi => ?_)
        · rw [Matrix.updateRow_ne (ne_of_mem_of_not_mem hi ha)]
          exact hs i (Finset.mem_insert_of_mem hi)
        · by_cases h : i = a
          · subst h
            exact ⟨x, Matrix.updateRow_self⟩
          · rw [Matrix.updateRow_ne h]
            exact hM' i (by simp [h, hi])
      | zero =>
        rw [Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp, mul_zero]
        exact N.zero_mem
      | add v w _ _ wed_100 hw =>
        rw [Matrix.det_updateRow_add, mul_add]
        exact N.add_mem wed_100 hw
      | smul r v _ wed_100 =>
        have h := N.smul_mem r wed_100
        rwa [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, mul_comm (r : K), mul_assoc,
          ← Matrix.det_updateRow_smul, ← Subalgebra.smul_def] at h
    simpa using key (M a) (hs a (Finset.mem_insert_self a s))

theorem volume_mul_jacobian_mem (hy : ∀ a, y a ≠ 0) {c : ι} {f : Fin g → K} (hf : ∀ i, f i ∈ exists_chart_for_parameter_fiber B y c) :
    P.volume * (Matrix.of fun i j => P.deriv j (f i)).det ∈ exists_chart_for_parameter_fiber B y c := by
  have h := P.det_mem_of_rows_mem_span (exists_chart_for_parameter_fiber B y c)
    (Submodule.map (Algebra.linearMap (exists_chart_for_parameter_fiber B y c) K) (⊤ : Ideal (exists_chart_for_parameter_fiber B y c))) P.index_eq (fun F => ⟨algebraMap B _ (P.minor F), trivial, by
      simp [P.matrix_strict_bound]⟩) (Matrix.of fun i j => P.deriv j (f i))
    fun i => P.derivation_mem_span_of_vanish hy (hf i)
  obtain ⟨z, _, hz⟩ := h
  rw [← hz]
  exact z.2

theorem complement_jacobian_mem_chart (hy : ∀ a, y a ≠ 0) (c : ι) (I : Fin g → ι) : P.complement_jacobian c I ∈ exists_chart_for_parameter_fiber B y c :=
  P.volume_mul_jacobian_mem hy fun i => div_coordinate_mem_chart_1 y (I i) c

theorem chart_span_eq_top (hy : ∀ a, y a ≠ 0) (c : ι) :
    Ideal.span (Set.range fun I => (⟨P.complement_jacobian c I, P.complement_jacobian_mem_chart hy c I⟩ : exists_chart_for_parameter_fiber B y c)) = ⊤ := by
  set J := Ideal.span (Set.range fun I => (⟨P.complement_jacobian c I, P.complement_jacobian_mem_chart hy c I⟩ : exists_chart_for_parameter_fiber B y c))
  have hmem : ∀ E, algebraMap B (exists_chart_for_parameter_fiber B y c) (P.minor E) ∈ J := by
    intro E
    obtain ⟨z, hz, h_loc_8389⟩ := P.det_mem_of_rows_mem_span (exists_chart_for_parameter_fiber B y c)
      (Submodule.map (Algebra.linearMap (exists_chart_for_parameter_fiber B y c) K) J) (fun a j => P.deriv j (y a / y c))
      (fun I => ⟨_, Ideal.subset_span ⟨I, rfl⟩, rfl⟩) (Matrix.of fun i j => P.index_eq (E i) j)
      fun i => P.index_mem_span_ratio_derivatives hy c (E i)
    have e : z = algebraMap B (exists_chart_for_parameter_fiber B y c) (P.minor E) := by
      apply Subtype.ext
      simp only [Algebra.linearMap_apply] at h_loc_8389
      simp only [SubalgebraClass.coe_algebraMap, P.matrix_strict_bound]
      exact h_loc_8389
    rw [← e]
    exact hz
  have h : Ideal.map (algebraMap B (exists_chart_for_parameter_fiber B y c)) (Ideal.span (Set.range P.minor)) ≤ J := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨E, rfl⟩, rfl⟩
    exact hmem E
  rwa [P.ideal_matrix_eq, Ideal.map_top, top_le_iff] at h

end GeneratingPointData

end w_arith.number_field_valuation_condition_1
