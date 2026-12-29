# Labels

## The lattice

The four labels form a lattice. Going up adds marks, and going down removes them:

```
          untrusted private
           /             \
      untrusted        private
           \             /
               clean
```
When two pieces of data are combined, the result is untrusted if either one is, and private if either one is. For example, untrusted joined with private is untrusted private. So mixing data never makes it look safer than it is.

The meet of two labels is untrusted only if both are, and private only if both are. It completes the lattice, but Mitra never uses it to combine data.


## Where the idea comes from

Dorothy E. Denning,
[A Lattice Model of Secure Information Flow](https://courses.cs.duke.edu/spring15/cps210/readings/ifc-denning76.pdf),
Communications of the ACM, 1976. [REFERENCES.md](REFERENCES.md) lists the other sources.
