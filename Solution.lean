module

public import Kummer2413

/-!
# Kummer's Theorem 2.4.13

The proof cuts out one-dimensional germs in the two local rings. The local
dimension lower bound uses equidimensionality of the source. We retain the
target hypothesis from the thesis, although this argument does not need it.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace Kummer

universe u

/-- Mario Kummer, *From Hyperbolic Polynomials to Real Fibered Morphisms*
(2016), Theorem 2.4.13, p. 23. For a dominant real fibered morphism of
equidimensional varieties over a real closed field, the differential at a
rational point where both varieties are smooth is a linear isomorphism. -/
theorem theorem_2_4_13 {R : Type u} [Field R] [IsRealClosed R] {X Y : Scheme.{u}}
    (pX : X ⟶ Spec (.of R)) (pY : Y ⟶ Spec (.of R))
    (hX : Variety pX) (hY : Variety pY)
    (heX : Equidimensional X) (_heY : Equidimensional Y)
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (hd : IsDominant f) (hr : RealFibered f)
    (x : Spec (.of R) ⟶ X) (hx : x ≫ pX = 𝟙 _)
    (hsx : SmoothPoint x) (hsy : SmoothPoint (x ≫ f)) :
    Function.Bijective (tangentMap (x := x) f hf rfl) := by
  exact tangentMap_bijective_local (dvrNonramification R) f hf hx hr hsx hsy
    (hr.quasiFiniteAt hX hY hf hx) (local_dimension_lower hX hY heX f hf hd hx)

end Kummer
