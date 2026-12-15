import P.RadicalModuleHypotheses_M20782
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1

namespace ArithmeticLinearRelations
variable {s N d : ℕ} {A B K : Type} [CommRing A] [CommRing B] [Field K]

theorem valuation_le_of_mul_mem (O : ValuationSubring K) {x : K} : O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨fun z => by simp [z] at h, h.le, by rw [h, inv_one]⟩, fun ⟨a, b, c⟩ => le_antisymm b ?_⟩
  exact (inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a))).1 c

theorem exi_138 (O : ValuationSubring K) {F : matrix_coordinate_polynomial s N K} (h : F ≠ 0) :
    ∃ α, F.coeff α ≠ 0 ∧ ∀ β, (C (F.coeff α)⁻¹ * F).coeff β ∈ O := by
  obtain ⟨α, m, e⟩ := F.support.exists_max_image (fun α => O.valuation (F.coeff α)) (support_nonempty.2 h)
  have z := mem_support_iff.1 m
  refine ⟨α, z, fun β => ?_⟩
  rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 ((map_ne_zero _).2 z)), mul_one]
  by_cases b : β ∈ F.support
  · exact e β b
  · simp [notMem_support_iff.1 b]

theorem gen_mono_of_span_le {J J' : Type} {G : J → is_polynomial_map N A} {G' : J' → is_polynomial_map N A}
    (h : Submodule.span A (Set.range G) ≤ Submodule.span A (Set.range G')) : gen G ≤ gen G' :=
  Ideal.span_le.2 fun _ m => Submodule.span_subset_span A (is_polynomial_map N A) _ (h (Submodule.subset_span m))

theorem lattice_span_comap (k : analytic_polynomial_condition_14) (ψ : A →+* B) {I : Ideal (is_polynomial_map N B)} (h : exists_nsmul_mem_lattice_span I = I) :
    exists_nsmul_mem_lattice_span (I.comap (map ψ)) = I.comap (map ψ) :=
  le_antisymm (fun f m => Ideal.mem_comap.2 (h.le fun l => (m l).imp fun e p => by
    simpa using Ideal.mem_comap.1 p)) (k N A _).1

theorem ratio_generators_map (k : arithmetic_valuation_hypothesis) (ψ : A →+* B) (F : matrix_coordinate_polynomial s N A) : gen (exists_ratio_generators d (map ψ F)) = (gen (exists_ratio_generators d F)).map (map ψ) := by
  obtain ⟨e, -, h⟩ := (k s N d).1
  have : exists_ratio_generators d (map ψ F) = map ψ ∘ exists_ratio_generators d F := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [h, Function.comp_apply, coeff_map, coeff_map, h]
  rw [this, gen, gen, Ideal.map_span, Set.range_comp]

theorem ratio_generators_constant_mul (k : arithmetic_valuation_hypothesis) (u : A) (F : matrix_coordinate_polynomial s N A) : gen (exists_ratio_generators d (C u * F)) ≤ gen (exists_ratio_generators d F) := by
  obtain ⟨e, -, h⟩ := (k s N d).1
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun β => ?_)
  have : exists_ratio_generators d (C u * F) β = C u * exists_ratio_generators d F β := MvPolynomial.ext _ _ fun α => by rw [h, coeff_C_mul, coeff_C_mul, h]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)

theorem polynomial_action_equivariant (k : RadicalModuleHypotheses) {F : matrix_coordinate_polynomial s N A} (h : matrix_polynomial_degree_bound d F) (u : Aˣ) (g : GL (Fin N) A) :
    eval_eq_zero_of_mapped_theta_vanishing d (C (u : A) * matrix_action_on_polynomial g.val F) = move g (eval_eq_zero_of_mapped_theta_vanishing d F) := by
  have a : gen (exists_ratio_generators d (C (u : A) * matrix_action_on_polynomial g.val F)) = gen (exists_ratio_generators d (matrix_action_on_polynomial g.val F)) := le_antisymm (ratio_generators_constant_mul k.exists_ratio_generators _ _) (by
    have := ratio_generators_constant_mul (d := d) k.exists_ratio_generators (u⁻¹ : Aˣ).val (C (u : A) * matrix_action_on_polynomial g.val F)
    rwa [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul] at this)
  have b := ((k.exists_ratio_generators s N d).2 A F h).2.1 g
  have c := k.move N A (gen (exists_ratio_generators d F)) g
  rw [eval_eq_zero_of_mapped_theta_vanishing, eval_eq_zero_of_mapped_theta_vanishing, a, le_antisymm (gen_mono_of_span_le b.le) (gen_mono_of_span_le b.ge), c.2.2.2.2.1, c.2.2.2.1]

theorem lift (O : ValuationSubring K) (g : GL (Fin N) K) (h : ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) :
    ∃ g₀ : GL (Fin N) O, g₀.val.map O.subtype = g.val := by
  have e : ∀ (a b : Matrix (Fin N) (Fin N) O), a.map O.subtype * b.map O.subtype = 1 → a * b = 1 := fun a b p =>
    Matrix.map_injective (f := O.subtype) Subtype.val_injective (by
      show (a * b).map O.subtype = (1 : Matrix (Fin N) (Fin N) O).map O.subtype
      rw [Matrix.map_mul, p, Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨⟨.of fun i j => ⟨_, (h i j).1⟩, .of fun i j => ⟨_, (h i j).2⟩, e _ _ g.mul_inv, e _ _ g.inv_mul⟩, rfl⟩

theorem map_subst_1 (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A) (f : is_polynomial_map N A) :
    map ψ (subst g f) = subst (g.map ψ) (map ψ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q a b => simp only [subst, map_add] at a b ⊢; rw [a, b]
  | mul_X p i a => simp only [subst, map_mul] at a ⊢; rw [a]; simp

theorem comap_move_eq_move_comap (k : polynomial_analytic_condition_1) (ψ : A →+* B) (g₀ : GL (Fin N) A) (g : GL (Fin N) B) (e : g₀.val.map ψ = g.val)
    (I : Ideal (is_polynomial_map N B)) : (move g I).comap (map ψ) = move g₀ (I.comap (map ψ)) := by
  have a : move g₀⁻¹ ((move g I).comap (map ψ)) = I.comap (map ψ) := Ideal.ext fun f => by
    rw [← (k N A _ g₀).2.1, (k N A _ g₀⁻¹).2.2.1, inv_mul_cancel, (k N A _ g₀).1, Ideal.mem_comap, Ideal.mem_comap, map_subst_1, e,
      (k N B I g).2.1]
  rw [← a, (k N A _ g₀⁻¹).2.2.1, inv_mul_cancel, (k N A _ g₀).1]

end ArithmeticLinearRelations

open ArithmeticLinearRelations in
theorem valuation_extension_of_radical_ideal : RadicalModuleHypotheses → local_ideal_condition_of_flat_projective_family → field_extension_type → bounded_sum_intermediate_field_condition := by
  intro k exists_polynomial_mobius_transform vanishing_of_monomial_relations s N n d a b K _ O F mu
  have is_semisimple_ad_of_commuting : ∀ (L : Type) [Field L] (G : matrix_coordinate_polynomial s N L), exists_nsmul_mem_lattice_span (eval_eq_zero_of_mapped_theta_vanishing d G) = eval_eq_zero_of_mapped_theta_vanishing d G := fun L _ G => (k.sat N L _).2.1
  refine ⟨fun z => ⟨?_, fun m => ⟨⟨fun _ => trivial, ?_⟩, ?_⟩⟩, polynomial_action_equivariant k mu, fun ⟨⟨p1, α, p2⟩, m⟩ =>
    ⟨⟨⟨p1, α, p2⟩, _, ?_, exists_polynomial_mobius_transform N n d a b O _ m fun u f u0 h => ?_, m.canonical⟩, fun u g u1 h => ?_, fun L _ _ O' e => ?_⟩⟩
  · obtain ⟨α, q, r⟩ := exi_138 O z
    exact ⟨Units.mk0 _ (inv_ne_zero q), r, α, by rw [Units.val_mk0, coeff_C_mul, inv_mul_cancel₀ q, map_one]⟩
  · obtain ⟨α, q, -⟩ := exi_138 O z
    exact ⟨α, (valuation_le_of_mul_mem ⊤).2 ⟨q, trivial, trivial⟩⟩
  · let ψ : K →+* (⊤ : ValuationSubring K) := (RingHom.id K).codRestrict _ fun _ => trivial
    have e : (eval_eq_zero_of_mapped_theta_vanishing d F).map (map ψ) = (eval_eq_zero_of_mapped_theta_vanishing d F).comap (map (⊤ : ValuationSubring K).subtype) :=
      le_antisymm (Ideal.map_le_iff_le_comap.2 fun f q => by
        rw [Ideal.mem_comap, Ideal.mem_comap, map_map, show (⊤ : ValuationSubring K).subtype.comp ψ = RingHom.id K from rfl, map_id]
        exact q) fun f q => by
          have := Ideal.mem_map_of_mem (map ψ) (Ideal.mem_comap.1 q)
          rwa [map_map, show ψ.comp (⊤ : ValuationSubring K).subtype = RingHom.id _ from rfl, map_id] at this
    have := ((k.sat N K _).2.2.2.2.2.2 _ ψ).2.2.2.2 n d a b m
    rwa [e, lattice_span_comap k.sat _ (is_semisimple_ad_of_commuting K F)] at this
  · rw [(vanishing_of_monomial_relations N K K O O (RingHom.id O) _ fun _ => rfl).1, is_semisimple_ad_of_commuting]
  · rw [Ideal.mem_comap, map_mul, map_C] at h
    exact (Ideal.unit_mul_mem_iff_mem _ ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 h
  · obtain ⟨u0, mem_subfield_of_algebraic_sequence, -⟩ := (valuation_le_of_mul_mem O).1 u1
    obtain ⟨g₀, e⟩ := lift O g h
    have it := fun G : matrix_coordinate_polynomial s N K => (k.matrix_action_on_polynomial s N K G).2.2.2.2.2.2.2.2.1 O.toSubring
    have bilinear_operation_bound : ∀ c, matrix_action_on_polynomial (g⁻¹).val (C c * (C u * matrix_action_on_polynomial g.val F)) = C (c * u) * F := fun c => by
      rw [← mul_assoc, ← C_mul, (k.matrix_action_on_polynomial s N K _).2.2.1, (k.matrix_action_on_polynomial s N K _).2.1, Units.mul_inv, (k.matrix_action_on_polynomial s N K _).1]
    have ist_101 : ∀ β, (C u * matrix_action_on_polynomial g.val F).coeff β ∈ O := fun β => by
      rw [coeff_C_mul]
      exact mul_mem mem_subfield_of_algebraic_sequence (it F g.val p1 (fun i j => (h i j).1) β)
    refine ⟨⟨ist_101, ?_⟩, ?_⟩
    · obtain ⟨β, q, r⟩ := exi_138 O (F := C u * matrix_action_on_polynomial g.val F) fun z => by
        have := bilinear_operation_bound 1
        rw [z, mul_zero, matrix_action_on_polynomial, map_zero, one_mul] at this
        refine ((valuation_le_of_mul_mem O).1 p2).1 ?_
        rw [(mul_eq_zero.1 this.symm).resolve_left (C_ne_zero.2 u0)]
        simp
      have := it _ (g⁻¹).val r (fun i j => (h i j).2) α
      rw [bilinear_operation_bound, coeff_C_mul] at this
      replace this := (O.valuation_le_one_iff _).2 this
      rw [map_mul, map_mul, u1, p2, mul_one, mul_one] at this
      exact ⟨β, (valuation_le_of_mul_mem O).2 ⟨q, ist_101 β, (O.valuation_le_one_iff _).1 this⟩⟩
    · have := polynomial_action_equivariant k mu (Units.mk0 u u0) g
      rw [Units.val_mk0] at this
      rw [this, comap_move_eq_move_comap k.move _ g₀ g e]
      exact (k.ideal_field_of_smooth_hypersurface N n a b O _ g₀).2 d m
  · have up : ∀ x ∈ O, algebraMap K L x ∈ O' := fun x q => ValuationSubring.mem_comap.1 (e.ge q)
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := (valuation_le_of_mul_mem O).1 p2
    refine ⟨⟨fun β => by rw [coeff_map]; exact up _ (p1 β), α, ?_⟩, ?_⟩
    · rw [coeff_map]
      exact (valuation_le_of_mul_mem O').2 ⟨(map_ne_zero _).2 bracket_quadratic_form_le, up _ definable_formula_exists_arrays, by rw [← map_inv₀]; exact up _ eva_104⟩
    · let f : O →+* O' := ((algebraMap K L).comp O.subtype).codRestrict O' fun x => up _ x.2
      have e1 : eval_eq_zero_of_mapped_theta_vanishing d (map (algebraMap K L) F) = (eval_eq_zero_of_mapped_theta_vanishing d F).map (map (algebraMap K L)) := by
        rw [eval_eq_zero_of_mapped_theta_vanishing, eval_eq_zero_of_mapped_theta_vanishing, ratio_generators_map k.exists_ratio_generators, (k.field N K L _).2.1]
      have := ((k.sat N O _).2.2.2.2.2.2 _ f).2.2.2.2 n d a b m
      rwa [← (vanishing_of_monomial_relations N K L O O' f _ fun _ => rfl).2, ← e1, lattice_span_comap k.sat _ (is_semisimple_ad_of_commuting L _)] at this

end ProjectiveVarieties_1
