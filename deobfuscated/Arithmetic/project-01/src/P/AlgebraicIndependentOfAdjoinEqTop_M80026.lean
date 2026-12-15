import P.ChainOfInjectiveReindexing_M50399
import P.EqOfScaleEstimateEq_M59915

namespace PlaneCurveParametrizationData

open int_106 DualLieFrames is_dependent_over_set ComplexArithmetic.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : Equ_100} [NumberField M] {E : ℚ → Alg_100} {θ : auxiliary_index_type n → Alg_100}
  {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)} {e : Alg_100 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (auxiliary_index_type n)} {R : Finset (auxiliary_index_type n)} {F : V n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure SymplecticLatticeFrame (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  eva_110 : ∀ i j, β (u i) (u j) = 0
  elliptic_quotient_parameter : ∀ i j, β (v i) (v j) = 0
  unflatten_column : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem SymplecticLatticeFrame.algebraic_independent_of_adjoin_eq_top (alt : ∀ x y, β x y = -β y x) (G : SymplecticLatticeFrame β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.elliptic_quotient_parameter, G.unflatten_column] using congrArg (fun x => β x (v i)) ha
  · simpa [G.eva_110, G.unflatten_column] using congrArg (β (u i)) ha

theorem SymplecticLatticeFrame.con_101 (alt : ∀ x y, β x y = -β y x) (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : SymplecticLatticeFrame β Λ u v) {w : W} (hΛ : w ∈ Λ)
    (hw : T.paired_frame_operator β u v w ≠ 0) : ∃ u' v' : Option κ → W, SymplecticLatticeFrame β Λ u' v' := by
  have valuation_eq_one_iff_mem_and_inv : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.unflatten_column]; split_ifs <;> simp
  have ske_100 : ∀ w j, β (T.paired_frame_operator β u v w) (u j) = 0 ∧ β (T.paired_frame_operator β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [T.paired_frame_operator, LinearMap.sum_apply, G.eva_110, G.elliptic_quotient_parameter, G.unflatten_column, valuation_eq_one_iff_mem_and_inv]
  have cont_diff_at_smul_fderiv_apply : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, T.paired_frame_operator β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => cont_diff_at_smul_fderiv_apply hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => cont_diff_at_smul_fderiv_apply hw (G.mem i).1 (G.mem i).2))
  have hx := ske_100 w
  have hx' := mem w hΛ
  generalize T.paired_frame_operator β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := ske_100 y
  have a : β x (T.paired_frame_operator β u v y) = d := by simp [T.paired_frame_operator, hx, y2]
  have hy' := mem y mixed_anticommutator_eq_scaled_delta
  generalize T.paired_frame_operator β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have ope_100 : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, ope_100 hx, G.eva_110]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, ope_100 hy, G.elliptic_quotient_parameter]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, ope_100 hy, G.unflatten_column]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem exists_symplectic_lattice_frame [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      SymplecticLatticeFrame β Λ u v ∧ ∀ w ∈ Λ, T.paired_frame_operator β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      SymplecticLatticeFrame β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.con_101 alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.algebraic_independent_of_adjoin_eq_top alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def polynomial_index_basis (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (auxiliary_index_type n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def index_bilinear_form (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (auxiliary_index_type n) :=
  LinearMap.mk₂ ℚ auxiliary_polynomial_substitution_1 (fun _ _ _ => by simp [auxiliary_polynomial_substitution_1]; ring) (fun _ _ _ => by simp [auxiliary_polynomial_substitution_1]; ring)
    (fun _ _ _ => by simp [auxiliary_polynomial_substitution_1]; ring) fun _ _ _ => by simp [auxiliary_polynomial_substitution_1]; ring

omit [DecidableEq n] in
theorem product_basis_repr (a : auxiliary_index_type n) : ∀ i, (polynomial_index_basis n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [polynomial_index_basis]

theorem auxiliary_substitution_basis (a : auxiliary_index_type n) (i : n) :
    auxiliary_polynomial_substitution_1 a (polynomial_index_basis n (.inr i)) = a.1 i ∧ auxiliary_polynomial_substitution_1 a (polynomial_index_basis n (.inl i)) = -a.2 i := by
  simp [polynomial_index_basis, auxiliary_polynomial_substitution_1, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem pairing_skew_symmetric (a b : auxiliary_index_type n) : index_bilinear_form n a b = -index_bilinear_form n b a := by
  simp [index_bilinear_form, auxiliary_polynomial_substitution_1, dotProduct_comm]

omit [DecidableEq n] in
theorem mem_lattice_iff_integral_coords {a : auxiliary_index_type n} : a ∈ NondegenerateAdjointRepresentation n ↔ ∀ i, ∃ z : ℤ, (polynomial_index_basis n).repr a i = z := by
  simp [NondegenerateAdjointRepresentation, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, product_basis_repr,
    eq_comm]

theorem matrix_term_mem (i) : polynomial_index_basis n i ∈ NondegenerateAdjointRepresentation n := mem_lattice_iff_integral_coords.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem exists_integer_pairing {a b : auxiliary_index_type n} (ha : a ∈ NondegenerateAdjointRepresentation n) (hb : b ∈ NondegenerateAdjointRepresentation n) : ∃ z : ℤ, auxiliary_polynomial_substitution_1 a b = z := by
  choose x hx using mem_lattice_iff_integral_coords.1 ha
  choose y hy using mem_lattice_iff_integral_coords.1 hb
  simp only [product_basis_repr] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [auxiliary_polynomial_substitution_1, dotProduct, ← hx, ← hy]

theorem eq_zero_of_basis_substitution {ι : Type} (v : Module.Basis ι ℚ (auxiliary_index_type n)) {a : auxiliary_index_type n} (h : ∀ i, auxiliary_polynomial_substitution_1 (v i) a = 0) :
    a = 0 := by
  have : (index_bilinear_form n).flip a = 0 := v.ext h
  have k := fun i => (pairing_skew_symmetric a (polynomial_index_basis n i)).trans (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (auxiliary_substitution_basis a i).1.symm.trans ((k _).trans neg_zero))
    (funext fun i => neg_eq_zero.1 ((auxiliary_substitution_basis a i).2.symm.trans ((k _).trans neg_zero)))

end PlaneCurveParametrizationData
