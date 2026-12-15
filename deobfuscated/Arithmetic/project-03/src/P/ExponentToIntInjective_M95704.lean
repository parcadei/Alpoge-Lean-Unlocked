module
public import P.HomogeneousKernelPresentationCondition_M15964

@[expose] public section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial GradedFreeComplex

variable {ι B : Type*} [CommRing B]

private theorem exponent_to_int_injective : Function.Injective (exponent_to_int ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [exponent_to_int] using congrFun h i

private theorem polynomial_ring_hom_injective : Function.Injective (polynomial_ring_hom ι B) :=
  AddMonoidAlgebra.mapDomain_injective exponent_to_int_injective

private theorem coeff_polynomial_ring_hom (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (polynomial_ring_hom ι B p).coeff (exponent_to_int ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective exponent_to_int_injective _ _

private theorem support_exponent_nonneg {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (polynomial_ring_hom ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

private theorem exists_polynomial_of_nonneg_support [Finite ι] (f : polynomial_algebra_2 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, polynomial_ring_hom ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ exponent_to_int_injective f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [exponent_to_int, hf a ha i]

private theorem mem_homogeneous_submodule_of_degree_1 [Fintype ι] {p : MvPolynomial ι B} {k : ℤ}
    (h : is_homogeneous_degree k (polynomial_ring_hom ι B p)) :
    p ∈ (if 0 ≤ k then homogeneousSubmodule ι B k.toNat else ⊥) := by
  have hsum : ∀ d : ι →₀ ℕ, p.coeff d ≠ 0 → ((Finsupp.degree d : ℕ) : ℤ) = k := fun d hd => by
    rw [← h _ (by rwa [Finsupp.mem_support_iff, coeff_polynomial_ring_hom]), Finsupp.degree_eq_sum]
    simp [exponent_to_int]
  split_ifs with hk
  · rw [mem_homogeneousSubmodule]
    intro d hd
    change Finsupp.weight (fun _ => 1) d = _
    rw [← Finsupp.degree_eq_weight_one]
    have := hsum d hd
    omega
  · rw [Submodule.mem_bot]
    ext d
    by_contra hd
    have := hsum d hd
    omega

private theorem neg_add_mem_support_of_shift {b a : ι → ℤ} {f : polynomial_algebra_2 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem finite_polynomial_condition_1 : local_cycle_lifting := by
  classical
  intro ι B _ _ C j d₀ hex J blo_104 m w h_loc_9472 hhom hw
  set N₁ : ℕ := (Finset.univ.biUnion fun l => (w l).coeff.support).sup fun a =>
    Finset.univ.sup fun i => (-a i).toNat
  have hN₁ : ∀ l, ∀ a ∈ (w l).coeff.support, ∀ i, -a i ≤ N₁ := fun l a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun i => (-a i).toNat) ≤ N₁ :=
      Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat)
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, ha⟩)
    omega
  set N : ℕ := N₁ + (d₀ - m).toNat
  set b : ι → ℤ := fun i => if i ∈ J then (N : ℤ) else 0
  set x : polynomial_algebra_2 ι B := AddMonoidAlgebra.single b 1
  have h_loc_615 : ∑ i, b i = N * J.card := by
    simp [b, Finset.sum_ite_mem, mul_comm]
  set d : ℤ := m + N * J.card
  have house_nonneg_1 : ∀ l, ∀ a ∈ (x * w l).coeff.support, ∀ i, 0 ≤ a i := fun l a ha i => by
    have ha' := neg_add_mem_support_of_shift ha
    by_cases hi : i ∈ J
    · have := hN₁ l _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, b, hi, ite_true] at this
      omega
    · have := h_loc_9472 l _ ha' i hi
      simpa [b, hi] using this
  have h_loc_7379 : ∀ l, is_homogeneous_degree (d - C.twist (j + 1) l) (x * w l) := fun l a ha => by
    have := hhom l _ (neg_add_mem_support_of_shift ha)
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      h_loc_615, GradedFreeComplex.polynomial_bound_of_radial_contraction] at this
    omega
  choose p hp using fun l => exists_polynomial_of_nonneg_support (x * w l) (house_nonneg_1 l)
  have hpx : polynomial_ring_hom ι B ∘ p = x • w := funext fun l => hp l
  have hpd : d₀ ≤ d := by
    have : 1 ≤ J.card := Finset.card_pos.2 blo_104
    have : (N : ℤ) ≤ N * J.card := le_mul_of_one_le_right (by positivity) (by exact_mod_cast this)
    omega
  have h_mem_472 : p ∈ C.local_sq_error_cutoff_estimate (j + 1) d := Submodule.mem_pi.2 fun l _ => by
    exact mem_homogeneous_submodule_of_degree_1 (by rw [hp l]; exact h_loc_7379 l)
  have h_mem_1302 : (C.diff j).mulVec p = 0 := funext fun k => polynomial_ring_hom_injective <| by
    rw [RingHom.map_mulVec, hpx, Matrix.mulVec_smul, hw, smul_zero]
    simp
  obtain ⟨u₀, h_mem_1062⟩ := hex d hpd p h_mem_472 h_mem_1302
  refine ⟨AddMonoidAlgebra.single (-b) (1 : B) • (polynomial_ring_hom ι B ∘ u₀), fun l a ha i hi => ?_, ?_⟩
  · have := support_exponent_nonneg (neg_add_mem_support_of_shift ha) i
    simpa [b, hi] using this
  · have is_unit_of_matrix_base_change : ((C.diff (j + 1)).map (polynomial_ring_hom ι B)).mulVec (polynomial_ring_hom ι B ∘ u₀) =
        polynomial_ring_hom ι B ∘ p := funext fun k => by rw [← RingHom.map_mulVec, h_mem_1062]; rfl
    rw [Matrix.mulVec_smul, is_unit_of_matrix_base_change, hpx, smul_smul, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def, one_smul]

end w_arith.AbelianHeights_1.curve_open_pair_data
