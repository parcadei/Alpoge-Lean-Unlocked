module
public import P.BasisCoordinatesMod_M45971

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.PrimeIdeals
open Ari_102 com_125.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem map_coordinate_sum {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* prime_field_alg_closure P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : mem_of_coordinate_extension D N) :
    ι (exists_uniform_adjoint_residual_bound b x) = ∑ c, ZMod.castHom hPN (prime_field_alg_closure P) (x c) * ι (b c) := by
  simp only [exists_uniform_adjoint_residual_bound, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [zsmul_eq_mul, ZMod.castHom_apply, Int.cast_natCast, ZMod.natCast_val]

theorem coordinate_lift_add_under_embedding {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* prime_field_alg_closure P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x y : mem_of_coordinate_extension D N) :
    ι (exists_uniform_adjoint_residual_bound b (x + y)) = ι (exists_uniform_adjoint_residual_bound b x) + ι (exists_uniform_adjoint_residual_bound b y) := by
  rw [map_coordinate_sum b ι hPN, map_coordinate_sum b ι hPN, map_coordinate_sum b ι hPN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem lift_translate_apply {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* prime_field_alg_closure P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : mem_of_coordinate_extension D N) (t : O) :
    ι (exists_uniform_adjoint_residual_bound b (translate_coordinates b x t)) = ι (exists_uniform_adjoint_residual_bound b x) + ι t := by
  rw [translate_coordinates, coordinate_lift_add_under_embedding b ι hPN]
  congr 1
  rw [map_coordinate_sum b ι hPN]
  conv_rhs => rw [← b.sum_repr t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [basis_coordinates_mod, map_intCast, map_zsmul, zsmul_eq_mul, map_mul]

theorem quotient_lift_coordinates {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* prime_field_alg_closure P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    Function.Surjective fun x : mem_of_coordinate_extension D N => Ideal.Quotient.mk (RingHom.ker ι) (exists_uniform_adjoint_residual_bound b x) := by
  intro a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨translate_coordinates b 0 t, ?_⟩
  show Ideal.Quotient.mk _ (exists_uniform_adjoint_residual_bound b (translate_coordinates b 0 t)) = Ideal.Quotient.mk _ t
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, lift_translate_apply b ι hPN, sub_eq_zero]
  simp [exists_uniform_adjoint_residual_bound]

theorem exists_quotient_product_equiv {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* prime_field_alg_closure P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    ∃ (R : Type) (_ : Fintype R) (e : mem_of_coordinate_extension D N ≃ (O ⧸ RingHom.ker ι) × R),
      ∀ x, (e x).1 = Ideal.Quotient.mk (RingHom.ker ι) (exists_uniform_adjoint_residual_bound b x) := by
  classical
  let f : mem_of_coordinate_extension D N →+ O ⧸ RingHom.ker ι :=
    { toFun := fun x => Ideal.Quotient.mk (RingHom.ker ι) (exists_uniform_adjoint_residual_bound b x)
      map_zero' := by simp [exists_uniform_adjoint_residual_bound]
      map_add' := fun x y => by
        show Ideal.Quotient.mk _ (exists_uniform_adjoint_residual_bound b (x + y)) = Ideal.Quotient.mk _ (exists_uniform_adjoint_residual_bound b x) + Ideal.Quotient.mk _ (exists_uniform_adjoint_residual_bound b y)
        rw [← RingHom.map_add, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_add,
          coordinate_lift_add_under_embedding b ι hPN, sub_self] }
  have hf : Function.Surjective f := quotient_lift_coordinates b ι hPN
  have hs : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  refine ⟨f.ker, Fintype.ofFinite _,
    { toFun := fun x => (f x, ⟨x - Function.surjInv hf (f x), by
          rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
      invFun := fun p => Function.surjInv hf p.1 + p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨a, r⟩ := p
        have h1 : f (Function.surjInv hf a + r) = a := by
          rw [map_add, hs, (AddMonoidHom.mem_ker).1 r.2, add_zero]
        refine Prod.ext h1 (Subtype.ext ?_)
        simp [h1] }, fun x => rfl⟩

end com_125.Field.PrimeIdeals
