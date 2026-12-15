module
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_extension_of_intermediate
open w_arith.V MvPolynomial

variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

theorem val_eq_hom_of_mem {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem _)]
  exact map_one z.φ

theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem _)]
  exact map_zero z.φ

theorem has_value_at_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (add_mem hx hy), ← map_add]
  rfl

theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (mul_mem hx hy), ← map_mul]
  rfl

theorem place_val_linear_combination {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∑ a ∈ s, f a) ∈ z.A ∧ z.val (∑ a ∈ s, f a) = ∑ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simpa using place_val_zero z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h1 h2, by rw [has_value_at_add z h1 h2, h3]⟩

theorem has_value_at_prod {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∏ a ∈ s, f a) ∈ z.A ∧ z.val (∏ a ∈ s, f a) = ∏ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨one_mem _, by simpa using val_100 z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨mul_mem h1 h2, by rw [residue_congr_mul z h1 h2, h3]⟩

theorem specialization_bound_of_alg_size {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← val_100 z, ← mul_inv_cancel₀ h0, residue_congr_mul z hx hx', h, zero_mul] : (1 : F) = 0)

theorem val_aeval_div {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hxy : x / y ∈ z.A) (hy0 : z.val y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  have h_loc_1219 : y ≠ 0 := fun h => hy0 (by rw [h, place_val_zero])
  rw [eq_div_iff hy0, ← residue_congr_mul z hxy hy, div_mul_cancel₀ _ h_loc_1219]

variable {k : Type} [Field k] [Algebra k K]

def integer_to_subring (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

theorem integer_to_subring_apply (hk : ∀ c : k, algebraMap k K c ∈ z.A) (c : k) :
    integer_to_subring z hk c = z.val (algebraMap k K c) := (val_eq_hom_of_mem z (hk c)).symm

theorem place_aeval (hk : ∀ c : k, algebraMap k K c ∈ z.A) {σ : Type} (w : σ → K) (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial σ k) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = eval₂ (integer_to_subring z hk) (fun l => z.val (w l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [integer_to_subring_apply] using hk a
  | add p q hp hq =>
    rw [map_add, eval₂_add]
    exact ⟨add_mem hp.1 hq.1, by rw [has_value_at_add z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p l hp =>
    rw [map_mul, eval₂_mul, aeval_X, eval₂_X]
    exact ⟨mul_mem hp.1 (hw l), by rw [residue_congr_mul z hp.1 (hw l), hp.2]⟩

end Corollaries_1.LogCotangent_1.number_field_extension_of_intermediate
